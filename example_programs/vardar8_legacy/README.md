# Vardar-8

Legacy DSL compatibility example. The primary [Vardar-8 example](../vardar8/README.md) uses ordinary executable exports and handwritten Lean and HOL4 projects.

A small 8-bit accumulator CPU written in Yugo and verified three ways:

- **Per-instruction contracts**: Z3 proves them, and the Lean kernel re-checks every
  proof.
- **A Lean-proved lemma**: it carries the one fact Z3 cannot prove.
- **A Lean refinement proof**: the translated emulator agrees with an independent
  reference model on every program.

`yugoc verify` runs all of it from the `[verify]` table in `yugo.toml`.

| Path | Contents |
| --- | --- |
| `src/cpu.yugo` | The executable CPU and instructions, plus the `shift_add` lemma and its proof bindings |
| `src/model.yugo` | The architecture DSL, seven bindings and finite trace |
| `src/main.yugo` | Runs a demonstration program and exits with 67; `vardar8 trace SEED COUNT` prints random runs |
| `src/cpu.test.yugo` | Unit tests |
| `proofs/Vardar.lean` | The Lean proof of the `shift_add` lemma |
| `proofs/VardarScript.sml` | The HOL4 proof of the `shift_add` lemma |
| `proofs/Spec.lean` | The reference semantics: natural numbers and plain multiplication, no Yugo |
| `proofs/RefinementGoals.lean` | The reviewed refinement statements, with no tactics |
| `proofs/ModelAgreement.lean` | The DSL relation agrees with independent `Spec.lean` |
| `proofs/Refinement.lean` | Composes generated step refinement with model agreement, then inducts over programs |
| `proofs/Differential.lean` | A `lean --run` harness that replays `trace` through the translated code |
| `scripts/validate.py` | Every check below, plus the mutation table |

## Running it

You need Yugo, Z3 4.15.4 and Lean 4.34.1. Pass their paths as flags. `yugoc` also reads
`$YUGO_LEAN`, and the validation script reads `$YUGO_Z3` and `$YUGO_LEAN`.

```sh
yugoc test
yugoc run                      # exits with 67
yugoc verify --verify-solver "$YUGO_Z3" --verify-lean "$YUGO_LEAN"
python3 scripts/validate.py --compiler yugoc --z3 "$YUGO_Z3" --lean "$YUGO_LEAN"
```

`yugoc verify` checks the generated contracts, seven exact direct-refinement goals,
a finite-list trace goal, the reviewed DSL/model agreement, and the reviewed step/run
claims. Its JSON report distinguishes these claims and records their goal identities.
All checked proofs use the Lean kernel without native-computation axioms.

## What each part shows

### Kernel-checked certificates

Z3 proves every obligation of the six instruction functions and `step`, of the
specification functions, of `byte_product`, and of the few standard-library helpers that a
project build verifies along with them. Lean then re-proves every selected obligation as a theorem.

Three proof hints exist only to make obligations cheap and stable:

- the mask `assert` in `adc`;
- `assert(pow2(8) == 256)` and `assert(shr(MathInt(b), 8) == 0)` in `byte_product`.

The generated scalar contracts retain calls to the operation relations, keeping the
dispatch goals compact. The validation script checks the entire package and its
mutations at the default solver resource limit.

### A Lean-proved lemma

The manual defines MUL as eight shift-and-add cycles: `partial_product(a, b, 8)`. The
emulator instead uses one host multiply.

`byte_product` proves that the two agree. Its key step is `shift_add`, an induction over
the cycles with nonlinear arithmetic over recursive specifications, which Z3 cannot do:

- Without hints, `shift_add` is `unknown` in three of three runs.
- With Yugo's own recursive-lemma scaffolding, it is still `unknown` in three of three
  runs. A smaller lemma about halving, by contrast, does prove with that scaffolding.
- Without the `shift_add` call, `byte_product` is `unknown` in three of three runs.

The 70-line induction in `proofs/Vardar.lean` proves `shift_add`, and the compiler checks
that its statement is exactly the Yugo lemma's.

**Why MUL is not itself a shift-and-add loop.** A loop whose invariants mention
`partial_product` overwhelms Z3:

- Each unfolding of the recursive specification produces the next one.
- Even the loop's trivial termination check took 15 s and 1.07 billion resource units in
  isolation.

So the implementation multiplies directly, and the relation to the manual is a separate
lemma.

### Machine-level Lean

The lemma statements use BitVec for machine integers. `Yugo.Exec` provides lemmas saying
when checked operations succeed (`add_unsigned_ok`, `convert_unsigned_ok`, ...). Together
with the `yugo_side` and `yugo_fields` tactics, these reduce a translated instruction to
its final register values.

### Translation and refinement

`--verify-refine vardar8.VardarEmulator` writes `YugoExport.lean` and generated proofs. It contains a Lean definition
for each instruction function and for `step`: checked arithmetic, conversions and shifts
return `Except Yugo.Trap`, and `inout` parameters become updated values.

The DSL describes every field on every path; bindings generate the instruction
contracts. The compiler automatically proves implementation-to-DSL refinement and
finite-list composition. `proofs/ModelAgreement.lean` separately proves the DSL's
relation agrees with `Spec.lean`, which remains independent and unchanged.
`model-agreements` pins exact reviewed goals; weakening a theorem to `True` fails.
`proofs/Refinement.lean` composes those results to prove:

- **`step_refines`**: one translated step never traps and matches `Spec.step` on the
  register values.
- **`run_refines`**: running any list of instructions through the translated `step`
  matches `Spec.run`.

Both depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The
report includes a digest of each theorem's statement, so reviewers can pin the statement
they approved.

The translator itself is trusted. `scripts/validate.py` therefore checks
`vardar8 trace 67 67` across the interpreter, the O0 build, the O2 build and
`proofs/Differential.lean`: all four are byte-identical, and Differential.lean also reports
zero disagreements with `Spec`.

### HOL4

`shift_add` also has a HOL4 proof, `proofs/VardarScript.sml`. On natural numbers, `shr`
divides by a power of two, `pow2` is that power and `bit_value` is the low bit of the
shifted value; the product identity then follows by induction on the cycle count.

The seven bindings and the finite trace also check in HOL4, through generated proofs over
the exported evaluator ([HOL4 refinements](../../docs/proof-backends.md#refinements)).
`ModelAgreement.lean` and `Refinement.lean` are Lean theorem files, which HOL4 cannot
check; HOL4 theorem files are `THEORYScript.sml` theories
([HOL4 theorem files](../../docs/proof-backends.md#theorem-files-and-model-agreements)).
Run HOL4 with a `[verify]` table that lists only `refine = ["vardar8.VardarEmulator"]`:

```sh
yugoc verify --verify-proof-backend hol4 --verify-hol4 "$YUGO_HOL4"
```

All eight refinement claims and the `shift_add` lemma check in about two minutes.

### Execution checks

The verifier is trusted too. `scripts/validate.py` runs `yugoc verify --verify-runs 67`:
each instruction function and `step` runs 67 times in the interpreter on CPU states and
instructions Z3 samples, and its contract is checked on the state each run produced
([execution checks](../../docs/verification.md#execution-checks)). Current pinned-toolchain
validation passes 67 samples for each function except `mul`, whose 67 samples are
inconclusive. This also reproduces with the compiler saved before the handwritten-project
migration. The strict legacy validation script stops at its all-runs-pass assertion;
those samples provide no execution evidence. Separately, all 223 certificates, eight
refinement claims and three model-agreement theorems check with a 600-second per-module
Lean deadline.

## Mutation table

`scripts/validate.py` applies each mutation to a fresh copy and checks the outcome.

| Mutation | Outcome |
| --- | --- |
| `adc` carry computed as `sum >= 255` | `vardar8.adc` is `unproven`, with a model |
| `lsr` carry taken from bit 7 | `vardar8.lsr` is `unproven` |
| `mul` drops the high byte | `vardar8.mul` is `unproven` |
| the `shift_add` call removed from `byte_product` | `vardar8.byte_product` is `unknown` |
| `shift_add`'s Lean proof replaced by `sorry` | E0405: the theorem depends on `sorryAx` |
| `shift_add` restated as a weaker theorem | E0405: the theorem is missing or has the wrong type |
| `inc` stops setting the zero flag, and its DSL relation leaves zero unconstrained | Generated contracts still prove, but model agreement no longer checks |
| Model agreement restated as `True` | The exact reviewed goal check rejects it |
| `Spec.lean`'s `inc` sets the zero flag wrongly | `ModelAgreement.lean` no longer checks |

The weakened-DSL mutation shows why the independent model matters: implementation
refinement alone cannot establish that the specification captures the architecture.

## Limits

- The demonstration program's loop over an array is not translated (arrays have no Lean
  translation yet). The refinement covers `step` folded over a Lean list, not a Yugo loop.
- `while` loops and recursion have no Lean translation yet. `for` loops over ranges do.
- The translator is trusted, and the differential trace only samples its behavior.
