# Splitting BLAKE3 trees across a strategy, proved in Lean

The claims call production's public `hash_across` and `hash_many` in [`tree.rs`](../../tree.rs), with
`hash_batches` of [`lib.rs`](../../../lib.rs) and `Batches` of
[`commonware-parallel`](../../../../../parallel/src/lib.rs), on a hasher that is the definition of
BLAKE3 and a strategy that splits at given cuts.
[`formal/README.md`](../../../../../formal/README.md) describes the method.

## What an auditor reads

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](claims.rs) | The claims. | All of it. |
| [`claims/inputs.rs`](claims/inputs.rs) | The messages and the cuts. | All of it. |
| [`environment/backend.rs`](environment/backend.rs) | `Reference`, the definition of BLAKE3 as a `Backend`, and `Cuts`, the strategy. | All of it. |
| [`environment/model.rs`](../../../../../blake3/src/formal/environment/model.rs) | The definition of BLAKE3, shared with the claims about `commonware-cryptography-blake3`. | All of it. |
| [`environment/harness.rs`](environment/harness.rs) | Loops and comparisons, and `hash_range`, which stands in for `Input::hash`. | `hash_range`. |
| [`formal/tests.rs`](tests.rs) | The claims for every set of cuts of small inputs, and `hash_range` against `Input::hash`. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| `hash_across` returns the digest of the message for every split into batches | `hash_across_is_blake3` | Safety and liveness |
| `hash_many` returns the digest of each message, in order, for every split into batches | `hash_many_is_blake3` | Safety and liveness |

## The backend and the strategy

A claim about every `Backend` can assume no more than that its functions return, so the claims fix
one: `Reference`. A shipping backend gives the same digests if its `start`, `update`, `finish`,
`hash_subtree`, `merge` and `hash` return what those of `Reference` do. The claims
`subtree_is_blake3`, `merge_is_blake3` and `hash_is_blake3` of
[`commonware-cryptography-blake3`](../../../../../blake3/src/formal/README.md) say so of the functions
that its backend calls. No theorem joins the two.

A `Strategy` promises batches that partition the run in order. `Cuts` makes a batch end at every
number of its list that lies beyond the last cut and inside the run, so some list makes any such
partition. It runs the batches one after the other: the functions that production passes have no
effects, so another order returns the same values.

## What is not proved

| Gap | Why |
| --- | --- |
| Messages of several parts, and so `Input::seek` and `Input::subtree`. | Aeneas rejects loops over a slice of slices. Under `cfg(lawful)`, `hash_across` takes one part and `Input::hash` is `hash_range`, which hashes the same ranges of one slice; the test `hash_range_matches_input` compares the two. |
| The backends `Blake3` of this crate and of `commonware-cryptography-blake3`. | The first calls the `blake3` crate, which is not extracted. For the second, see above. |
| `Rayon`, and that a strategy keeps its promise. | Aeneas does not translate threads. |
| The kernel that a caller passes to `hash_many`. | The claim passes one that hashes each message in turn. |
| The estimate of the work, and the number of batches. | They decide how a run splits, and the claims hold for every split. |
