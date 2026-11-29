# Danube header decoder

A small binary decoder with ordinary Yugo code and handwritten Lean/HOL4 proofs.
It accepts a four-byte array and an available-byte count. Counts below four return
`truncated` before inspecting any field; otherwise it checks magic `67`, accepts
only flag values `0` and `1`, and decodes the last two bytes as a big-endian `u16`.
Bit zero indicates urgency. Invalid magic takes precedence over invalid flags.
Counts above four have the same meaning as four: this component reads one header.

`decode_span` takes a borrowed view of any length and returns the decoded outcome
and the consumed byte count. Short views return `truncated`. The first four bytes
determine the outcome. Success consumes four bytes, and errors consume zero.
`decode_window` borrows a six-byte array and decodes the interior four bytes.

## Check it

From the repository root, with the pinned tools installed:

```sh
build/release/yugoc test --manifest-path example_programs/danube_header/yugo.toml --interpret
build/release/yugoc test --manifest-path example_programs/danube_header/yugo.toml
build/release/yugoc test --manifest-path example_programs/danube_header/yugo.toml --release
build/release/yugoc proof export --backend all --manifest-path example_programs/danube_header/yugo.toml
```

Run `lake update` once in `proofs/lean` after export. Set `YUGO_LEAN` to the pinned
Lean executable and `YUGO_HOL4` to Holmake, then:

```sh
build/release/yugoc proof check --backend all --fresh --format text \
  --manifest-path example_programs/danube_header/yugo.toml \
  --verify-proof-timeout-ms 900000
```

Tests cover every flag byte, every high length byte, maximum length, and error
precedence. Each prover's registered `decode_refines` claim quantifies over **all
four input bytes and every available count**, establishes successful completion,
and relates the result to an independent natural-number specification. The span
and window claims establish the corresponding result and consumed length for
every valid input. The goal digests are pinned in the manifest. These are proofs about the exported model;
the compiler, primitive models and native backend remain trusted as described in
[handwritten proofs](../../docs/handwritten-proofs.md).

`src/decoder.yugo` is the reusable component; `src/main.yugo` is a tiny executable
demonstration. Each native project separates its independent `Spec`, reviewed
`Goals`, and implementation-dependent `Proofs`. The proofs use named completion
rules and field accessors and do not mention generated block IDs or choose a fuel
bound. The `be16_runs` helper proves that widening and combining two bytes cannot
overflow a 16-bit result.
