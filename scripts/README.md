# Development scripts

Run scripts with Python 3 from the repository root. Their filenames and command-line
options are unchanged; use the subdirectory paths below.

| Directory | Purpose |
| --- | --- |
| `generators/` | Standard library tables, numeric coefficients, conformance fixtures, and pinned locale input imports. Includes the shared `table_assets.py` helper. |
| `tests/` | Reference comparisons, native and Linux acceptance checks, and the `stdlib_coverage.py` report. |
| `tools/` | Source formatting audits and preparation of the pinned HOL4 checkout. |
| `math/` | C++ sources and headers used to derive or validate mathematical constants and coefficients. |

For example:

```sh
python3 scripts/generators/generate_unicode.py --check
python3 scripts/tests/stdlib_coverage.py --summary
python3 scripts/tools/audit_source_format.py --help
```

Most scripts accept `--help` for their options and use `build/release/yugoc` by
default when they need a compiler. Some reference checks require additional tools
such as MPFR, ICU, or a Linux runner; inspect their options before running them.
`generate_numeric.py` and `generate_float_tables.py` regenerate their outputs
directly without command-line options.
