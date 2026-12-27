# Niš bit reader

The reader loads eight bytes starting at a byte offset in a read-only span.
The offset can be unaligned. Both functions trap if the window is incomplete.

- `prefix` counts the consecutive zero bits from the most significant end.
  It returns 64 when the entire window is zero.
- `peek` skips 0 through 7 bits and returns the next eight as a `u64`.
  It asserts that the skip is in range. Skipping four bits in `84 37`
  (hexadecimal) yields `43`, or 67.

The [HOL4 specification](proofs/hol4/SpecScript.sml) defines a prefix by
the position of the first set bit. It defines a peek by extracting from
the first **two** bytes. The [goals](proofs/hol4/GoalsScript.sml) quantify
over arbitrary bytes before and after the window, every eight-byte window,
and every valid skip. Both require successful execution. The
[proofs](proofs/hol4/ProofsScript.sml) use the generated completion equations.
Both goal digests are pinned in [yugo.toml](yugo.toml).

## Run from the repository root

Set `YUGOC` to the compiler executable and `YUGO_HOL4` to the installed
Holmake executable. The default native test profile is debug.

```sh
manifest=example_programs/nis_bit_reader/yugo.toml
"$YUGOC" test --manifest-path "$manifest" --interpret
"$YUGOC" test --manifest-path "$manifest"
"$YUGOC" test --manifest-path "$manifest" --release
"$YUGOC" proof check --backend hol4 --fresh --format text \
  --manifest-path "$manifest" --verify-hol4 "$YUGO_HOL4"
```

The two checked theorems concern the exported Yugo model.
