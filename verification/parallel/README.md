# The shape of a sequential fold, proved in Lean

One claim calls production's public `Strategy::fold` of `Sequential` in
[`parallel/src/lib.rs`](../../parallel/src/lib.rs). This target extracts it from
`commonware-parallel` itself, with cargo lawful and the options of the table
`[package.commonware-parallel]` of [`lawful.toml`](../../lawful.toml).
[`verification/README.md`](../README.md) describes the method.

## What an auditor reads

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](../../parallel/src/formal/claims.rs) | `sequential_fold_is_fold_tree`. | All of it. |
| [`claims/inputs.rs`](../../parallel/src/formal/claims/inputs.rs) | `SequentialFoldIsFoldTree`: the items folded. | All of it. |
| [`claims/terms.rs`](../../parallel/src/formal/claims/terms.rs) | `Term`, what a fold returns when its operations record their calls; the recording `identity`, `fold` and `reduce`; and `is_fold_tree`, with `segment_end` and `tree_end`, which says when a term is a fold tree of the items. | All of it. |
| [`formal/tests.rs`](../../parallel/src/formal/tests.rs) | The claim on fixed and arbitrary items, and terms that `is_fold_tree` accepts and rejects. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| `Sequential`'s `fold` returns a fold tree of its items: each leaf folds a contiguous segment from the identity in order, `reduce_op` combines only whole subtrees, and the segments from left to right are the items | `sequential_fold_is_fold_tree` | Safety |

## The fold tree

A strategy is free to split the items and to combine the parts in any shape. A fold tree is the
relation that every such shape satisfies and that no other order of calls does:

```text
tree    := segment | reduce_op(tree, tree)
segment := identity() | fold_op(segment, item)
```

read from left to right, the items of the segments are the items of the fold. So `fold_op` never
receives a result of `reduce_op`, and no item is dropped, repeated or reordered. `is_fold_tree`
checks exactly this of a `Term`, which records the calls instead of computing a value. For
`Sequential` the tree is one segment, which `sequential_fold_is_fold_tree` does not state: it
states the relation that a caller may rely on for any strategy.

## What is not proved

| Gap | Why |
| --- | --- |
| Accumulators other than `Term`, and items other than `u64`. | The claim runs `fold` on the recording operations. `fold` is generic in its accumulator and operations, so it makes the same calls for every one; Lean does not prove that step. |
| `Rayon`, and every other `Strategy`. | Their folds run on threads, which Aeneas does not translate. `is_fold_tree` states the relation for them; nothing checks that they satisfy it. |
| `Sequential`'s `fold_init`, `try_fold` and the other methods of `Strategy`. | `fold_init` gives `fold_op` a mutable borrow, which Aeneas cannot translate for a generic operation, and `try_fold` calls `Iterator::try_fold`, which has no Lean model. `lawful.toml` leaves them out. |
| Iterators other than a slice's. | The claim folds `input.items.iter()`. Production's loop is extracted for every iterator, and the proof uses the Lean model of the slice iterator. |

The production change for the extraction is that `Sequential` implements `fold` itself, as a
loop over the items, instead of inheriting the default that calls `fold_init`; the formal module
compiles under `cfg(lawful)`.

## Running it

`sh verification/parallel/check.sh` runs the tests of the formal module and
`cargo lawful check -p commonware-parallel`, which proves the claim with the proofs of
[`proofs/CommonwareParallel`](../proofs/CommonwareParallel). `FAST=1` skips the Rust tests.
