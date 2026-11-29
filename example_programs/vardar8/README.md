# Vardar-8: handwritten proof projects

Vardar-8 is a small executable CPU example with independent architecture models in
Lean and HOL4. The implementation uses ordinary Yugo functions: no contracts,
`@verify`, specification DSL or solver is needed. The older DSL workflow remains
available in [vardar8_legacy](../vardar8_legacy/README.md).

The CPU has 8-bit A and B registers, carry and zero flags, and a 16-bit program
counter. It implements ADC, AND (`mask`), LSR, MUL, INC and JMP. MUL writes its
16-bit product to B:A. Arithmetic and PC wrapping are explicit in the source.
The demo finishes with A = 67.

```sh
yugoc run --manifest-path example_programs/vardar8/yugo.toml
yugoc test --manifest-path example_programs/vardar8/yugo.toml
yugoc test --manifest-path example_programs/vardar8/yugo.toml --interpret
yugoc test --manifest-path example_programs/vardar8/yugo.toml --release
```

The demo exits with status 67. Trace mode runs deterministic programs whose lengths
cycle through 0…67:

```sh
yugoc run --manifest-path example_programs/vardar8/yugo.toml -- trace 67 68
```

## Proof layout

`src/cpu.yugo` defines the implementation and `run67`, which executes a prefix of a
fixed `[Instruction; 67]` with an ordinary while loop and a runtime assertion that
`count <= 67`. The demo, trace generator and boundary tests call this function.

Each directory in `proofs/{lean,hol4}` contains:

- **Spec**: an independent mathematical architecture, without generated imports;
- **Goals**: the reviewed abstraction relation and propositions;
- **Proofs**, **Runner**, **BoundedRunner**, plus Lean **Instructions**: handwritten proofs.

HOL4 also has a handwritten **Implementation** theory. It is the only handwritten
HOL4 file that spells generated Vardar names and module hashes. It exports stable
notation such as `step_exec`, `step_runs`, `runner_runs`, `runner_loop`, `cpu_mk`
and `op_adc`, plus named reduction and monotonicity rules. `Spec` remains independent;
`Goals` and the proof theories import `ImplementationTheory`. Shared `YugoExec`
primitives, such as `YgxOk` and `ygx_bind`, remain visible to the proofs.

The manifest registers ten claims per backend: six instruction refinements, the
instruction dispatcher, arbitrary finite-list composition, and two `run67` claims.
The `Runner` proof uses source-named completion rules and a loop invariant, without
CFG block IDs or fuel arithmetic. `BoundedRunner` preserves the separate resource
claim. Both cover every initial CPU, every 67-entry program and every count at most 67.
The resource claim proves a completed result at fuel 256 agreeing with the architecture's execution
of the selected prefix. Completion rules out both traps and fuel exhaustion.
Generated monotonicity extends the result to larger evaluation depths. The
finite-list theorem describes composition of `step`; the separate runner theorem
connects the actual compiled while-loop model to that composition.

Compiler-owned models are generated into `build/proof/<backend>/generated`. Do not
edit those files. Specifications and proofs live outside that directory and survive
regeneration. Registered goal digests detect changes to reviewed specifications;
implementation digests change independently.

For example, `Runner` states `step_runs c i next` and rewrites `runner_loop_eq`.
The adapter binds these to `y_vardar8_2estep_exec_runs` and
`y_vardar8_2erun67_exec_loop_1_eq`. Renaming Yugo `step` to `execute` changes the
generated function/module names; update those bindings in `ImplementationScript.sml`
using `build/proof/hol4/generated/export.json`. The other HOL4 theories can remain
unchanged for this name-only change. These aliases preserve the original HOL terms
and checked theorems; they do not replace implementation semantics.

Adapter edits change the reviewed goal-source closure, so review the binding diff
and current goal digests before updating the manifest pins. Then check again.
Signature, behavior, loop structure or evaluation-depth changes may need proof
changes as well. In particular, `BoundedRunner` still depends on the current CFG
and depth bound through its adapter bindings. Lean currently uses generated names
directly. See [adapter details](../../docs/handwritten-proofs.md#handwritten-hol4-adapters).

## Check the proofs

Use the pinned tools described in [Proof backends](../../docs/proof-backends.md).
Set `YUGO_LEAN` and `YUGO_HOL4` to the Lean and **Holmake** binaries,
or pass `--verify-lean` and `--verify-hol4`.

```sh
yugoc proof export --backend all --manifest-path example_programs/vardar8/yugo.toml
# On initial setup, resolve the local generated Lake dependency explicitly:
(cd example_programs/vardar8/proofs/lean && lake update)
yugoc proof check --backend all --manifest-path example_programs/vardar8/yugo.toml
yugoc proof check --backend all --fresh --manifest-path example_programs/vardar8/yugo.toml
# Check just the Lean completion claim, with readable feedback:
yugoc proof check --claim Runner:Vardar.runner_completes --format text \
  --manifest-path example_programs/vardar8/yugo.toml
```

Checking never fetches dependencies or updates locks. It builds the native projects,
checks exact theorem/goal bindings and approved assumptions, and runs independent
Lean checking or HOL article replay. A successful native build alone is not a
certificate. Inspect `checked` and each claim's `status` in the JSON output.

## Validation

```sh
python3 example_programs/vardar8/scripts/validate.py \
  --compiler build/release/yugoc --lean /path/to/lean \
  --hol4 /path/to/Holmake
```

The script checks interpreted and native O0/O2 tests; compares 68 execution traces
with an independent Python architecture; checks the ten registered claims in each
prover; and checks 16 concrete exported executions per prover, including wrapping
arithmetic, a full-length program, assertion failure and fuel exhaustion. Commands
use argument vectors and deadlines; logs go to ignored `build/validation.jsonl`.
`--native-only` runs the interpreter/native portion without prover installations.

To check proof maintenance across equivalent implementation refactors:

```sh
python3 example_programs/vardar8/scripts/refactors.py \
  --compiler build/release/yugoc --lean /path/to/lean --hol4 /path/to/Holmake
```

This checks the same completion proofs and goal pins after adding a local and
inserting a branch before the loop. It also requires both provers to reject an
incorrect increment. Each case runs in an isolated copy; reports and tool logs
are retained under `build/refactor-evidence` with commands in `build/refactors.jsonl`.
The repository's broader [differential corpus](../../docs/handwritten-proofs.md#examples-and-translation-checks)
also covers scalar boundaries, casts, traps and aggregate updates.

To check HOL4 name adaptation specifically:

```sh
python3 example_programs/vardar8/scripts/adapter.py \
  --compiler build/release/yugoc --hol4 /path/to/Holmake
```

In an isolated copy this renames `step` to `execute`, rejects the stale adapter,
updates only the adapter among the handwritten theories, and requires old pins to
be rejected. After reviewing that exact name substitution, the fixture updates its
own pins and checks all ten claims. A deliberately incorrect dispatcher must still
fail. The script verifies that `Spec`, `Goals` and all proof scripts stayed byte
identical; it never updates the repository's manifest. Reports, commands and native
tool logs are retained under `build/adapter-evidence` and `build/adapter.jsonl`.

The C++ `[proof-project-live]` tests additionally exercise a mutable fixed-array
loop, bounds traps, vendored native dependencies, fresh goal pins, changed
implementations and dependency contents, wrong theorem types, unapproved axioms,
and protection of reviewed files during HOL proof production. Set `YUGO_TEST_LEAN` and
`YUGO_TEST_HOL4` to enable those tests.

The frontend, extraction and semantic printer remain trusted. These proofs concern
the exported executable model; they do not certify LLVM, native code generation,
the runtime, physical resources or the architecture specification itself. See
[Handwritten proof projects](../../docs/handwritten-proofs.md) for the supported
subset, embedding API, resource limits and trust boundary.
