# JSON tool

A standalone Yugo JSON library and command-line formatter. It exercises parsing,
owned buffers, scoped views, Unicode, checked conversions, generic writers,
allocation failures, and system effects. It has no external package dependencies.

## Run

From this directory with `yugoc` on your PATH:

```sh
yugoc build --release
printf '%s' '{"city":"İzmir","value":1.2300}' | build/release/json_tool
build/release/json_tool --compact input.json
build/release/json_tool --check input.json
build/release/json_tool -- --filename-starting-with-a-dash
```

Usage: `json_tool [--compact | --check] [FILE|-]`, or `json_tool --help`.
Omitting FILE, or using `-`, reads stdin. Default output is pretty JSON with two-space
indentation; compact output removes optional whitespace. Both end in one LF.
`--check` emits nothing on success. Empty containers stay inline as `[]` and `{}`.
`--` ends option parsing. Conflicting modes, unknown options, and extra paths fail.

Exit status is **0** for success, **1** for invalid input, resource limits, or I/O
failure, and **2** for invalid arguments. Diagnostics go to stderr, with a stable
JSON code and one-based line and **byte** column for parse errors. The entire input
is parsed before JSON is written to stdout. Write failures may leave partial output.
Files are read only; output always goes to stdout.

```sh
# Equivalent interpreted invocation; allow enough steps for this example.
yugoc run --interpret --steps 50000000 -- --compact input.json
```

The library's `[test]` section causes the expected W0502 warning when it is a
dependency. Add `-Wno-ignored-manifest-section` to compiler commands to suppress
that warning; it does not indicate a program error.

## Reuse the library

[`lib/json`](lib/json/) is a separate library package, imported as `json`. This
executable's manifest grants it no tracked effects:

```toml
[dependencies]
json = { path = "lib/json", effects = [] }
```

Other projects can use a path to the same directory. Allocators and writers are
explicit parameters. Only the CLI accesses environment, input, and filesystem effects.

```yugo
import core
import json
import text

func read_port(_ source: ReadSpan<u8>) -> Result<i64, json.Diagnostic> {
    let document = json.parse(source, limits: json.Limits(),
        allocator: core.system_allocator())?
    let port = document.root().lookup(text.literal("port"))?
    if let value = port {
        return value.as_i64()
    }
    return .ok(67)
}
```

`parse` returns an owned, immutable `Document`; it copies decoded text and number
tokens and retains no input borrow. Input can be freed or reused immediately.
The document has a flat preorder node buffer and one text buffer, with geometric
growth and no allocation per node or string. Parsing, formatting, and destruction
do not recurse with input depth.

`Document.root()` returns a scoped `ValueView` borrowing the document:

| Operation | Result |
| --- | --- |
| `kind()`, `source_range()` | Value kind and original half-open byte range |
| `as_bool()`, `as_string()` | Boolean or borrowed decoded UTF-8 text |
| `number_spelling()` | Borrowed, unchanged JSON number token |
| `as_i64()`, `as_u64()`, `as_f64()` | Explicit checked numeric conversion |
| `count()` | Number of direct array elements or object members |
| `element(index)` | Array element; linear scan to the index |
| `elements()` | Ordered array iterator; `next()` returns a retained readonly view |
| `members()` | Ordered object iterator; each member has `key()` and `value()` |
| `lookup(key)` | Absent, unique value, or duplicate-key diagnostic; linear scan |

Fallible operations return `Result<…, Diagnostic>`; lookup wraps `Optional<ValueView>`.
Views have no public constructors or mutation API and cannot outlive their document.
`Values` and `Members` conform to `core.ViewIterator`: items borrow the document and
remain usable after advancing, moving or dropping the iterator. The existing
`core.enumerate` and `core.zip` adapters preserve this guarantee when their inputs
are view iterators. Traversing all direct children is linear in their count; subtree
boundaries skip nested descendants.
`node_count()` and `text_byte_count()` report the document's logical storage counts.

```yugo
var values = document.root().elements()?
guard let first = values.next() else { return .ok(0) }
guard let second = values.next() else { return .ok(0) }
drop(values)
return .ok(first.as_i64()? + second.as_i64()?)
```

This function-body fragment assumes a borrowed `Document` named `document` and a
`Result<i64, json.Diagnostic>` return type. The document must still outlive both views.

## JSON and numeric policy

The parser accepts exactly one [RFC 8259 JSON](https://www.rfc-editor.org/rfc/rfc8259)
value, including scalar roots, surrounded by JSON whitespace. It rejects comments,
trailing commas, leading-zero numbers, missing fraction/exponent digits, NaN,
Infinity, invalid UTF-8, a leading BOM, and unpaired UTF-16 surrogate escapes.
Valid surrogate pairs, every JSON escape, and escaped NUL are supported.

Number spelling is retained, including huge integers, `-0`, `1.2300`, and `1E+400`.
Parsing and formatting never convert numbers to floating point. Integer conversions
require a plain integer token and check range; `as_u64()` rejects a minus sign,
including `-0`. `as_f64()` rounds to binary64, can lose precision or underflow to
signed zero, and reports an error if conversion overflows to infinity.

Object member order and **all duplicate keys** are preserved. Lookup compares
decoded UTF-8 bytes, so `"a"` and `"\u0061"` conflict. It reports the second matching
key's source range and relates it to the first. No Unicode normalization is performed.
Member iteration remains available for ambiguous objects.

Formatting deterministically escapes quotes, backslashes, and controls; uses short
escapes where available and lowercase `\u00xx` otherwise; leaves `/` and other
Unicode text as UTF-8; and preserves all number tokens and members. This is a
lossless value/token formatter, not a byte-for-byte source-preserving formatter or
a canonical JSON implementation.

## Limits and diagnostics

| Library option | Default |
| --- | ---: |
| `Limits.input_bytes` | 16 MiB |
| `Limits.text_bytes` (decoded keys/strings plus number tokens) | 16 MiB |
| `Limits.nodes` (keys are not value nodes) | 1,000,000 |
| `Limits.depth` (nested containers, including empty ones) | 128 |
| `FormatOptions.output_bytes` | 64 MiB |

Zero is permitted; negative limits are errors. A scalar has container depth zero.
Allocation, limit, malformed-input, type, conversion, and ambiguous-lookup failures
are returned as values. Buffer capacity and temporary stacks add memory overhead
beyond the logical limits. The CLI uses defaults; library callers can change them.

`Diagnostic` contains `code`, `range`, and an optional `related` range.
`code_name(code)` produces the stable identifier; `message(diagnostic)` provides
an explanation. `location(input, offset)` computes lines and byte columns, counting
CRLF as one break and supporting lone CR/LF. EOF ranges are empty. Container and
unterminated-string errors can point back to the opening delimiter.

| Code | Meaning |
| --- | --- |
| JSON1001–JSON1005 | Expected value, trailing input, expected key, colon, or separator |
| JSON1006–JSON1012 | Invalid UTF-8, unterminated string, raw control, escape, surrogate, number, or BOM |
| JSON1100–JSON1105 | Input/text/node/depth limit, allocation failure, or negative limits |
| JSON2001–JSON2005 | Wrong type, non-integer spelling, numeric range, ambiguous key, or array bounds |

`json.format(document, to: &writer, options: json.FormatOptions(), allocator: allocator)`
writes through any `io.Writer`, handles short writes, and flushes on success.
It emits **no final newline**; the CLI adds one after formatting (outside the format
byte cap). `WriteError` distinguishes output limit, negative limit, allocation, and
underlying I/O errors; `write_message` explains them. Allocation, output-limit,
write, or flush failures can leave a partial prefix. An output cap does not make
formatting transactional.

## Verification

The library's scanners, text-pool updates and parser resource guarantees are verified
with Yugo's verifier and Z3 4.15.4
([verification](../../docs/verification.md)):

```sh
yugoc verify --manifest-path lib/json/yugo.toml --verify-solver "$YUGO_Z3" --verify-runs 67
```

`lib/json/src/grammar.yugo` states the grammar as specifications: whitespace, digits, hex
values, an automaton for RFC 8259 numbers, the meaning of an escape, and line breaks.
[`lib/json/src/models.yugo`](lib/json/src/models.yugo) connects that grammar to 14
executable functions through four DSL refinements:

| Refinement | Logical behavior |
| --- | --- |
| `JsonByteFunctions` | Decimal/hex classification, scalar encoding length, lowercase hex, and escaping a byte so it decodes to that byte |
| `JsonCursorScanners` | Immutable input bytes and an advancing cursor; explicit success and error outcomes for hex, Unicode escapes, numbers and literals |
| `JsonPoolFunctions` | Exact appended bytes or scalar encoding, preservation of the old prefix, and unchanged contents on text-limit/allocation failure |
| `JsonParser` | Logical output nodes and UTF-8 bytes, input/node/text limits, bounded node source ranges, and diagnostics inside the input |

For example, digit scanning describes both maximal successful consumption and failure
without changing the cursor:

```yugo
operation digits() -> Result<(), Diagnostic>
    requires 0 <= before.position && before.position <= before.bytes.count
{
    preserve bytes
    case .ok(_) {
        next position where before.position < after.position &&
            after.position <= before.bytes.count
        ensures forall (i: MathInt) {
            before.position <= i && i < after.position ==> is_decimal(before.bytes[i])
        }
        ensures after.position == before.bytes.count ||
            !is_decimal(before.bytes[after.position])
    }
    case .err(let problem) where before.position == before.bytes.count ||
        !is_decimal(before.bytes[before.position]) {
        preserve position
        ensures diagnostic_within(problem, before.bytes.count)
        ensures problem.code == .invalid_number
    }
}
```

The refinement projects `snapshot(input)` and `MathInt(cursor)` into that state and
binds `number_digits` to `digits()`. The implementation keeps its loop invariant and
termination measure; its contract comes from the model. Models and proof code are
erased before runtime code generation. Parser helpers with multiple mutable inputs
keep their handwritten contracts: DSL bindings currently support one mutable root.

Select one refinement and its dependencies with, for example:

```sh
yugoc verify --manifest-path lib/json/yugo.toml --verify-solver "$YUGO_Z3" \
  --verify-only json.JsonCursorScanners
```

These functions are proved against the grammar and models:

| Function | What is proved |
| --- | --- |
| `skip_space` | Everything skipped is whitespace, and it stops at the first byte that is not |
| `hex_digit`, `is_digit` | Exactly the hex or decimal digits, with their values |
| `hex_quad` | Succeeds exactly on four hex digits and returns their value |
| `escape_scalar` | Succeeds exactly on a valid escape (a short escape, `\uXXXX` outside the surrogates, or a surrogate pair), returns the Unicode scalar value it stands for, and advances by its length |
| `number_digits`, `number_token` | Digit scanning consumes the maximal nonempty digit run or fails without moving; a successful number token satisfies the number automaton |
| `literal_token` | Success consumes exactly the spelling; failure consumes only a matching prefix and stops at EOF or a real mismatch |
| `failure`, `at_failure` | Diagnostics point inside the input |
| `location` | The line is one more than the CR, LF and CRLF breaks before the offset |
| `scalar_length` | The UTF-8 length of a scalar value, 1 to 4 |
| `escape_byte`, `hex_char` | How the formatter escapes a byte; `escape_scalar` reads it back as the same byte |
| `stored_text` | Never panics on a range whose ends are scalar boundaries; returns those bytes |
| `append_text`, `append_scalar` | Append the view's bytes, or the scalar's UTF-8 encoding, within the limit; on failure report the given range and leave the pool as it was; distinguish a text-limit failure from allocation failure |
| `string_token` | The cursor stays in the input and diagnostics point into it; the pool only grows, within its limit, keeping its old text and a scalar boundary where it ended; each run it copies starts and ends on scalar boundaries, so `stored_text` cannot panic |
| `parse` and its helpers (`parse_value`, `parse_child`, `parse_containers`, `push_container`, `new_document`) | No trap on any input; on success at least the root and at most `limits.nodes` nodes, at most `limits.text_bytes` pool bytes, and the container stack never deeper than `limits.depth`; every diagnostic points into the input; `parse_containers` terminates (each step consumes input) |

The text layer rests on the verified `text` module ([verification](../../docs/verification.md#text)):
a `text.View` is well-formed UTF-8 by its type invariant, and so is a
`text.MutableString`. The parser keeps an invariant over its node arena (`arena_ok` in
`parser.yugo`): every node's source is a nonempty range of the input read so far, and every
node has fewer children than nodes after it, so counting children cannot overflow. It is
opaque, and five lemmas (`arena_empty`, `arena_node`, `arena_grown`, `arena_appended`,
`arena_updated`) are the only places that look inside.

Every function also has no trap on any input that meets its preconditions (bounds,
overflow, Char conversion) and keeps the cursor inside the input. With the `text` and
`core` functions and generated model relations they rely on, 152 functions prove,
covering 2,664 obligations. With `--verify-runs 67`, sampled inputs that meet each
function's preconditions are executed and checked; all runnable scanners pass, and
`parse` runs 67 times without trapping (its `Document` result
has private fields, so the runs do not read it back). The functions that take a
`StaticString`, a `text.View` or a value with private fields are untestable: drivers do not
build those. Solver verification and Lean kernel certification are separate claims;
direct executable refinement for sequences and containers remains unsupported.

The byte-helper refinement and its dependencies have **272/272 Lean kernel-checked
certificates**, without native-computation axioms:

```sh
yugoc verify --manifest-path lib/json/yugo.toml --verify-only json.JsonByteFunctions \
  --verify-solver "$YUGO_Z3" --verify-certify --verify-lean "$YUGO_LEAN" \
  --verify-lean-timeout-ms 600000
```

Full-library certification is incomplete: the attempted batch exhausted the overall
15-minute Lean invocation budget. Six entry-consistency checks also lack solver
witnesses (`text.utf8_after_ascii`, `utf8_extend`, `utf8_single`, `utf8_slice`,
`utf8_joined`, and `json.stored_text`). Increasing the per-module deadline does not
increase the overall invocation budget. These limits do not turn unchecked results
into kernel proofs.

Verification led to a few changes, none of which changes behavior (`scripts/validate.py`
compares bytes against its oracle as before):

- `at_failure` and `location` compute their minimum and maximum with `if`, since the
  generic `core.min`/`core.max` have no contracts.
- `literal_token` is an index loop: invariants cannot name the position of a `for`
  loop over a span.
- `append_scalar`'s UTF-8 length is `scalar_length`, and the formatter's escaping is one
  function, `escape_byte`, instead of string literals and a table lookup.
- `location` requires its source to be shorter than `Int.max` bytes: a source of
  `Int.max` line breaks would overflow the line count.
- `string_token` binds the view it appends (`piece`) so that its proof can name it.
- `parse` matches on `text.validate`'s result with `switch` instead of `core.map_error`
  and a closure (a closure that consumes its argument has no verification model).
- The parser's error paths bind their diagnostics (`missing`, `unexpected`, `closed`,
  `trailing`) so that proof blocks can state that they point into the input.

Not verified yet: the document views and lookups (they need the arena's preorder
structure: `next` pointers and child chains); that the parser accepts exactly RFC 8259
documents (no trailing commas is checked by the code, not stated as a property); that the
pool text equals the decoding of each string (the proofs show where text goes and that it
is well-formed, not which bytes); the formatter's output (it writes through `io.Writer`),
the CLI, and `as_f64` (floating point).

## Standalone validation

Dependency tests do not run automatically. Run both packages explicitly:

```sh
yugoc test --manifest-path lib/json/yugo.toml --interpret
yugoc test --interpret -Wno-ignored-manifest-section
yugoc test --manifest-path lib/json/yugo.toml --profile=release -O2
yugoc test --profile=release -O2 -Wno-ignored-manifest-section
python3 scripts/validate.py --compiler /path/to/yugoc --z3 /path/to/z3
```

With Z3 (`--z3` or `$YUGO_Z3`), the script also runs the [verification](#verification),
checks the DSL binding provenance and sampled runs, and rejects eight isolated
implementation mutations: premature digit termination, rejecting a matching literal,
wrong escape value, accepting an invalid hex digit, wrong text-limit error code,
wrong scalar encoding, a missing escape backslash, and a wrong invalid-limit diagnostic.
Mutation failures must be refuted postconditions, not timeouts or compilation errors.
Without Z3, these proof checks are skipped. The main report is saved as
`build/verification-main.json`; mutation reports go in `build/verification-mutations/`.

The Python standard-library script runs library and executable tests in debug/release
interpreter and native O0/O2 configurations, then exercises CLI status/streams,
stdin/files, limits, borrowed-view compile failures, seeded valid cases, byte
mutations, and every prefix of a representative document. Its Python JSON oracle
retains number tokens and duplicate pairs and distinguishes objects from arrays.
It checks exact pretty/compact bytes, idempotence, and interpreter/native parity.
Pass `--frontend /path/to/frontend/yugoc` for frontend-only checks and interpretation
under both profiles. Each subprocess has a deadline; temporary artifacts live under
ignored `build/`, with exact command/results in `build/validation.jsonl`.

Compile-fail fixtures live outside source discovery. All tests are local to these
projects; there is no Catch2, CMake, or CTest integration. There are no compiler
changes for this example.

Validated on macOS arm64: all 21 Yugo tests pass across interpreter/native configurations,
and all 680 subprocess checks pass with `--frontend` and `--z3`. See the
[validation records](../../docs/validation.md) and the
[first one](../../docs/example-programs.md#json-tool-validation-2026-10-09).

Querying, mutation, JSONL, in-place editing, `--output`, typed deserialization, and
ray-tracer scene loading are outside this implementation.
