# Struma fixed-backed subregions

`reclaim` allocates a parent word from a 14-word array. It leaves 72 bytes,
exactly enough for a 64-byte scratch header and a scratch word. After the
subregion closes, the parent uses all 72 bytes for a new array allocation.

Lean and HOL4 check that for every input, the parent sees the same remaining
byte count before opening and after closing scratch, the parent allocation
fills the reclaimed space, and the three observed values agree with their
inputs. In particular, the original parent word remains accessible after
reusing the scratch space.

Run from this directory with `yugoc` and the pinned prover tools on the path.

```sh
yugoc test --interpret
yugoc test
yugoc test --release
yugoc proof check --backend all --format text
```

The [feature coverage runner](../../docs/handwritten-proofs.md#examples-and-translation-checks)
shrinks the backing by one word in a temporary copy. The scratch header still
fits, and the scratch word then fails to allocate in the interpreter, O0, and
O2. Both provers reject the same proposition for that program.
