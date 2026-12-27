# Example programs

Most examples are standalone Yugo projects with a manifest and Yugo tests. The compiler's
`[baremetal]` suite tests kotor_kernel. Ottoman Saturn uses its own Metal launcher.
For manifest-based projects, enter the project directory with `yugoc` on your PATH and run

```sh
yugoc check
yugoc test
yugoc run --release
```

| Program | Description |
| --- | --- |
| [ray_tracer](ray_tracer/README.md) | Deterministic CPU path tracer with diffuse, metal, and glass spheres, SIMD math, parallel rendering, and PPM output. |
| [Ottoman Saturn](ottoman_saturn/README.md) | Interactive ringed planet with a GPU-generated cloud atlas, Yugo vertex and fragment shaders, and a Metal viewer for Apple Silicon Macs. |
| [json_tool](json_tool/README.md) | Reusable JSON library and CLI validator/formatter with borrowed views, exact number tokens, ordered duplicate members, and bounded parsing and output. |
| [vardar8](vardar8/README.md) | An 8-bit CPU with handwritten Lean and HOL4 proofs of its instructions and bounded runner (`yugoc proof check`). The older DSL example is preserved in [vardar8_legacy](vardar8_legacy/README.md). |
| [danube_header](danube_header/README.md) | A bounded binary header decoder with Lean and HOL4 proofs of truncation, field validation and big-endian length decoding. |
| [nis_bit_reader](nis_bit_reader/README.md) | A byte-span reader with HOL4 proofs for leading zero counts and unaligned bit extraction. |
| [varna_rotation](varna_rotation/README.md) | An ARM64 rotation kernel with a HOL4 proof that the encoded function matches its portable Yugo reference. |
| [kotor_kernel](kotor_kernel/README.md) | A bare-metal arm64 kernel for QEMU `virt`: translation on, a PL011 console, the GICv3 and the virtual timer counting 67 interrupts in a `@no_trap @no_alloc` handler, and a trap handler in Yugo (`yugoc run`; needs QEMU). |
| [ohrid_codec](ohrid_codec/README.md) | One encoder interface with generic requirements on both sides (`Encoder.encode<T>`, `Encodable.encode<E>`), serving binary, text and fingerprint formats through direct calls. |
| [drina_algorithms](drina_algorithms/README.md) | Generic search, insertion sort, merge, a min-heap and an in-place map with comparator and transform closures, every function proved by Z3 and re-checked by the Lean kernel, including permutation and allocation-failure contracts (`yugoc verify`; needs Z3 and Lean). |

These projects are independent of the compiler's Catch2/CTest suites. The smaller
language demonstrations remain in [`examples/`](../examples/).
