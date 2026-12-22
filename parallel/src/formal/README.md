# The shape of a sequential fold, proved in Lean

One claim calls production's public `Strategy::fold` of `Sequential` in
[`parallel/src/lib.rs`](../lib.rs), which `Sequential` takes from the trait: it calls `fold_init`,
which calls `Iterator::fold`. This target extracts it from `commonware-parallel` itself, with cargo lawful and the options of the table
`[package.commonware-parallel]` of [`lawful.toml`](../../../lawful.toml).
[`formal/README.md`](../../../formal/README.md) describes the method.

## What an auditor reads

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](claims.rs) | `sequential_fold_is_fold_tree`. | All of it. |
| [`claims/inputs.rs`](claims/inputs.rs) | `SequentialFoldIsFoldTree`: the items folded. | All of it. |
| [`claims/terms.rs`](claims/terms.rs) | `Term`, what a fold returns when its operations record their calls; the recording `identity`, `fold` and `reduce`; and `is_fold_tree`, with `segment_end` and `tree_end`, which says when a term is a fold tree of the items. | All of it. |
| [`formal/tests.rs`](tests.rs) | The claim on fixed and arbitrary items, and terms that `is_fold_tree` accepts and rejects. | As tests. |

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
| `Sequential`'s `fold_init` with a state, `try_fold` and the other methods of `Strategy`. | No claim runs them. `fold` calls `fold_init` with an empty state, and `lawful.toml` inlines this call. |
| That the iterators of the standard library that override `Iterator::fold` do what the provided method does | `--inline` in `lawful.toml` puts the provided method in place of any override, such as that of the slice iterator the claim folds. The assumption is audited against their documentation. |
| Iterators other than a slice's. | The claim folds `input.items.iter()`. The loop is extracted for every iterator, and the proof uses the Lean model of the slice iterator. |
