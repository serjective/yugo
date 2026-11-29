# One encoder interface, three formats

A small Yugo program built on [generic requirements](../../docs/generics.md#generic-requirements):
protocol methods with their own generic parameters. `Encodable.encode<E: Encoder>` describes a
value to any encoder, and `Encoder.encode<T: Encodable>` accepts any encodable value, so
neither side is known to the code that joins them. Every call still lowers to a direct call
of the concrete format; nothing is boxed or dispatched through a table.

The towns of the example (records, an enum with a payload, and a list) are encoded by one
set of `encode` methods into:

- `BinaryEncoder`: fixed-width big-endian bytes,
- `TextEncoder`: readable text such as `town(67, false, spring())`,
- `Fingerprint`: an FNV-1a hash of the binary form, computed without storing it,

plus `Counter`, which counts encoded values. A format can override the default
`Encoder.encode` to frame nested values; the tests' recording encoder does.

## Run

With `yugoc` on your PATH, run these commands from this directory:

```sh
yugoc check
yugoc test
yugoc run --release
```

In a compiler checkout, `../../build/release/yugoc` can replace `yugoc`. The program prints:

```text
list(town(38818, true, summer()), town(63376, true, winter(false)), town(67, false, spring()))
binary bytes: 35
values: 7
fingerprint: 5349585438637385881
```

## Files

| File | Contents |
| --- | --- |
| `src/codec.yugo` | The `Encoder` and `Encodable` protocols, `List`, `Counter` and `value_count` |
| `src/formats.yugo` | The binary, text and fingerprint encoders |
| `src/model.yugo` | `Town` and `Season`, and the example data |
| `src/main.yugo` | Encodes the towns in each format |
| `src/codec.test.yugo` | Tests of each format and of a recording encoder |

The protocols cannot form `any Encoder` values: a generic requirement has one instance per
argument type, which a witness table cannot hold. Code that needs an erased encoder declares a
separate protocol with the non-generic operations it uses.
