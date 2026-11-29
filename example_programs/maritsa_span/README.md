# Maritsa writable spans

`fill_right` splits an inout four-byte array into two writable spans,
fills the right span through a helper, and reads the first byte through
the left span. Lean and HOL4 prove that for every array `[a, b, c, d]`
and fill byte `x`, the function completes, returns `a`, and leaves the
array as `[a, b, x, x]`.

Run from this directory with `yugoc` and the pinned prover tools on the
path.

```sh
yugoc test --interpret
yugoc test
yugoc test --release
yugoc proof check --backend all --format text
```

The repository's [feature coverage runner](../../docs/handwritten-proofs.md#examples-and-translation-checks)
also tests a temporary copy with the split moved one element left. The
mutated function still completes and overwrites the second byte. The
interpreter and both native optimization levels detect the wrong value,
and both provers reject the frame theorem.
