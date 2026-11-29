# Drina algorithms

A small library of generic algorithms written in Yugo, with every function proved by Z3 and
every proof re-checked by the Lean kernel:

- **Binary search**: `lower_bound_by` and `binary_search_by` over a `ReadSpan`.
- **Insertion sort**: `insertion_sort_by` in place, proved sorted and a permutation of its input.
- **Merge**: `try_merge_by` into a new `Buffer`; any allocation may fail, and the result says so.
- **Min-heap**: `heap_try_push` and `heap_pop_min` over a `Buffer`, keeping heap order and
  counting every element.
- **Map**: `map_in_place` with a stateful (`CallMut`) closure.

The algorithms are generic over the element type and take a comparator or transform
closure. Each states the comparator laws it needs as preconditions over `less.ensures`.
The integer clients in `src/clients.yugo` discharge them from a concrete closure's
contract, `result == (a < b)`.

| Path | Contents |
| --- | --- |
| `src/search.yugo` | `midpoint`, `lower_bound_by`, `binary_search_by` |
| `src/sort.yugo` | `insertion_sort_by` |
| `src/merge.yugo` | `try_push_sorted`, `try_merge_by`, and the Result-facing `try_merge_result_by` |
| `src/models.yugo` | Generic heap/merge DSL models, refinements, and root-minimum induction |
| `src/heap.yugo` | `parent_of`, `sift_up`, `sift_down`, `heap_try_push`, `heap_pop_min` |
| `src/transform.yugo` | `map_in_place` |
| `src/multiset.yugo` | `occurrences` (opaque) and the lemmas the permutation proofs use |
| `src/clients.yugo` | Verified integer clients with concrete closures |
| `src/main.yugo` | A demonstration that exits with 67; `drina trace SEED COUNT` prints random runs |
| `src/algorithms.test.yugo` | Unit tests |
| `scripts/validate.py` | Every check below, plus the mutation table |

## Running it

You need Yugo, Z3 4.15.4 and Lean 4.34.1. Pass their paths as flags. `yugoc` also reads
`$YUGO_LEAN`, and the validation script reads `$YUGO_Z3` and `$YUGO_LEAN`.

```sh
yugoc test
yugoc run                      # exits with 67
yugoc verify --verify-solver "$YUGO_Z3" --verify-lean "$YUGO_LEAN"
python3 scripts/validate.py --compiler yugoc --z3 "$YUGO_Z3" --lean "$YUGO_LEAN"
```

The manifest enables Lean certification and sets bounded solver/Lean resources.
The DSL bindings supply complete heap and merge contracts, including allocation
failure. Ordinary compilation checks and erases the models without invoking Z3 or
Lean. Direct Lean translation of generic containers remains unsupported; these
claims use kernel-checked verification conditions.

## What each part shows

### Contracts a caller can use

- `lower_bound_by` needs what C++'s `lower_bound` needs: the span is partitioned by the
  comparison with the target (a `true` answer at j covers everything before j), and each
  comparison has exactly one outcome. The midpoint `lo + (hi - lo) / 2` lives in its own
  verified `midpoint`, so no overflow is possible and the search's queries hold no division.
- `insertion_sort_by` ensures no element is less than its left neighbour, and that every
  value occurs as often as before. It needs one answer per pair and asymmetry.
- `try_merge_by` ensures the merged buffer holds `a.count + b.count` elements in order,
  and preserves every input multiplicity, whenever it returns a buffer. The Result
  wrapper reports `.err(.allocation_failed)` explicitly. Allocation may fail at any step (`try_buffer`,
  `try_append`), and then the result is `none`; no contract assumes allocation succeeds.
- `heap_try_push` and `heap_pop_min` keep heap order: no element is less than its parent,
  for children `2p + 1` and `2p + 2`. Pushing adds one occurrence of the value; popping
  returns a global minimum and removes one occurrence of it. A decreasing parent-chain
  lemma proves the root is no greater than any element. Sift-up needs transitivity of
  both answers.
- `map_in_place` relates each new element to the old one through `transform.ensures`. The
  transform may count its calls in a `var` capture: its contract reads only what calls
  leave unchanged, and the loop keeps that part as an implicit invariant.

### How the proofs stay cheap

Proof engineering hints never make a false claim provable. These are the ones that matter
here:

- **An opaque multiset.** `occurrences(s, x, n)` counts `x` in a prefix of `s`. It is
  `@opaque`, so the algorithms reason only through four lemmas (`occurrences_step`,
  `same_prefix`, `update_one`, `swap_any`) that reveal it. Their queries carry no
  recursive definition.
- **Neighbour pairs.** Merge states sortedness over index pairs `(i, i + 1)` with the
  multipattern `{s[i], s[i + 1]}`: no pattern holds index arithmetic.
- **Oriented equalities.** The lemmas' element equalities trigger on reads of the newer
  sequence, so instantiation flows from what the goal mentions toward older versions.
- **Straight-line updates.** `try_push_sorted` keeps merge's loop free of the appended
  buffer's element-wise reasoning. In `sift_down`, each child choice swaps on its own path,
  so no array is merged from two branches before the next iteration's checks.
- **Assertions as stepping stones.** `heap_pop_min` asserts the popped prefix and the
  heap order below the root before `sift_down` needs them; `sift_down` asserts each pair a
  swap changes; insertion sort asserts, before each swap, the order of the two elements
  that become neighbours. Z3 needs few of these. They are there for the Lean kernel
  check, whose fixed automation does not search as widely.

### Execution checks

`yugoc verify --verify-runs 67` also runs each concrete client (`midpoint`,
`parent_of` and the seven in `src/clients.yugo`) 67 times in the interpreter, on inputs Z3
samples from its precondition, and checks its contract on what each run returned. The
generic algorithms and the closures are not run on their own: they run inside the
clients. Every client passes; a failure would be E0415, a proved contract that an
execution violates ([execution checks](../../docs/verification.md#execution-checks)).

### Differential checks

The verified clients are ordinary code at run time. `scripts/validate.py` checks that
`drina trace 67 67` is byte-identical under the interpreter, the O0 build and the O2 build,
and equal to an oracle that computes the same cases with Python's `sorted`, `bisect` and
`heapq`.

## Mutation table

`scripts/validate.py` applies each mutation to a fresh copy, with certification off, and
checks the outcome.

| Mutation | Outcome |
| --- | --- |
| merge repeatedly appends the first left element | The merge relation is not proved: sorted length alone cannot establish multiplicities |
| `midpoint` returns `(lo + hi) / 2` | `drina.midpoint` is `unproven`: the sum can overflow. Run with `--verify-runs`, the counterexample traps (`confirmed`) |
| insertion sort's inner loop stops at `j > 1` | `drina.insertion_sort_by` is `unproven`: a loop invariant fails |
| `sift_down` moves toward the larger child | `drina.sift_down` is `unproven` |
| `try_push_sorted` reports a failed `try_append` as success | `drina.try_push_sorted` is `unproven`: its postcondition fails |
| the `swap_any` call removed from insertion sort | `drina.insertion_sort_by` is `unproven` in three of three runs: with `occurrences` opaque, nothing relates the counts before and after a swap |
| the `occurrences_step` call removed from `heap_pop_min` | `drina.heap_pop_min` is `unknown` in three of three runs: with `occurrences` opaque, its multiset postcondition is not proved |
| the sort client's closure promises `a <= b` | `drina.sort_ascending` is `unproven`: `insertion_sort_by`'s asymmetry precondition fails |
| `push_smallest_first` claims that allocation always succeeds | `drina.push_smallest_first` is `unknown`: never proved |

The script accepts `unknown` or `resource-limit` for the two rows that are not refuted:
which one appears depends on how far the solver gets within its budgets.

## Limits

- Logical comparator templates support immutable `Call` contracts. Stateful or dynamic
  callable logic is outside this model subset.
- Translation to Lean definitions does not cover generic code, containers or closures
  (E0408).
- Protocol laws are not available, so a comparator's laws travel as preconditions over
  `less.ensures`.
- `Deque` and `HashMap` have no verification model.
