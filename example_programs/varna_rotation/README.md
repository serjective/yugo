# Varna ARM64 rotation

[The Yugo kernel](src/main.yugo) rotates a 64-bit word right. Its
`@reference` uses the portable `core.rotate_right` function. The kernel's
`requires by < 64` supplies the input restriction.

[The proof](proofs/hol4/ProofsScript.sml) uses HOL4's ARMv8 instruction
step theorems for the register rotation, move into X0 and return through
X30. It proves the result agrees with the reference and that X19–X29,
the stack pointer and all memory are unchanged on return. The theorem
covers the exported standalone object image.

Prepare HOL4's ARMv8 model.
From the repository root, with an LLVM-enabled compiler and the installed
Holmake executable, run

```sh
manifest=example_programs/varna_rotation/yugo.toml
"$YUGOC" test --manifest-path "$manifest" --release
"$YUGOC" proof export --backend hol4 --manifest-path "$manifest"
"$YUGOC" proof check --backend hol4 --fresh --format text \
  --manifest-path "$manifest" --verify-hol4 "$YUGO_HOL4" \
  --verify-proof-timeout-ms 900000
```

The test samples inputs for the kernel and its reference. The proof
checks the relationship for every input satisfying the precondition.
Running the example directly rotates 134 by one bit and exits with 67.

Inspect `build/proof/hol4/generated/YugoArm8Script.sml` inside this package
for the actual words and generated statement. The example pins the
`arm64-apple-macosx` export. If the target or allocation changes, review
the new image and step theorems before updating the pin.
