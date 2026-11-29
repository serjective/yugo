# Morava growable regions

`reserve` stores a word in a region with 64 bytes of initial payload
capacity. It then asks for 16 words, which requires another chunk. On
success, it reads the new payload and the earlier word. If the allocator
refuses growth, the returned request still contains its original word,
and a seven-word allocation uses the 56 bytes left in the first chunk.

Lean and HOL4 check these results for arbitrary payloads and allocator
schedules starting with `[true, true]` or `[true, false]`. They also check
that a schedule starting with `false` reports refusal of the first chunk.
Runtime tests use bounded arenas to realize those three outcomes.

Run from this directory with `yugoc` and the pinned prover tools on the path.

```sh
yugoc test --interpret
yugoc test
yugoc test --release
yugoc proof check --backend all --format text
```

The [feature coverage runner](../../docs/handwritten-proofs.md#examples-and-translation-checks)
allocates one extra word before the fallback in a temporary copy. The fallback
then fails after growth is refused in the interpreter, O0, and O2. Both provers
reject the same proposition for that program.
