# Tundzha fixed regions

`measure` opens a fixed region over a local `[UInt; 6]` array on the
64-bit core layout. The first 32 bytes hold the region header. A byte
allocation leaves 15 bytes. The next word takes seven bytes of padding
and eight bytes of data, filling the region.

Lean and HOL4 check that for all inputs, the third allocation returns
its original word, the region still has zero bytes remaining, and both
earlier payloads have their original values.

Run from this directory with `yugoc` and the pinned prover tools on the path.

```sh
yugoc test --interpret
yugoc test
yugoc test --release
yugoc proof check --backend all --format text
```

The [feature coverage runner](../../docs/handwritten-proofs.md#examples-and-translation-checks)
shrinks the backing by one word in a temporary copy. The second allocation
then fails in the interpreter, O0, and O2, and both provers reject the theorem.
