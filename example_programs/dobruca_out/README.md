# Dobruca out parameters

The constructor initializes the first field of a two-byte record through an
infallible out call. It then either fills the second field or returns the first
byte as an error. Lean and HOL4 prove completion for every pair of input bytes.
The destination holds both fields on success and is empty on failure. The
`assemble` wrapper uses `?` and returns the record on the success path.

Run from this directory with `yugoc` and the pinned prover tools on the path.

```sh
yugoc test --interpret
yugoc test
yugoc test --release
yugoc proof check --backend all --format text
```

The [feature coverage runner](../../docs/handwritten-proofs.md#examples-and-translation-checks)
reverses the constructor's condition in a temporary copy. Both source tests
then observe the wrong outcome in all three execution modes, and both provers
reject the theorem.
