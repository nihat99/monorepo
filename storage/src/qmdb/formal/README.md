# QMDB floor walk, index chains and exclusion proofs, proved in Lean

The claims run production's floor walk `Walk` in
[`storage/src/qmdb/floor.rs`](../floor.rs), which `any`'s batches
and `store` drive to advance a batch's inactivity floor; the chain cursor `Cursor` and iterator
`Values` in [`storage/src/index/storage.rs`](../../index/storage.rs), which walk the
locations that share one translated key; and an ordered database's public exclusion verifier
`ExclusionProof::verify` in
[`storage/src/qmdb/current/ordered/proof.rs`](../current/ordered/proof.rs)
with the search `find_next_key` for the next active key in
[`storage/src/qmdb/any/ordered/mod.rs`](../any/ordered/mod.rs).
[`formal/README.md`](../../../../formal/README.md) describes the method.

## What an auditor reads

cargo lawful extracts the files under proof and the formal modules from `commonware-storage`
itself, with the options of [`lawful.toml`](../../../../lawful.toml):

- [`floor.rs`](../floor.rs) holds `Walk` and its arithmetic over `Location`.
- [`index/storage.rs`](../../index/storage.rs) holds `Cursor`, with its `Drop`, and
  `Values`, over the trait `IndexEntry`, which the entries of the hash and tree maps implement, and
  the overflow map `Overflow`, a `std::collections::HashMap`.
- [`current/ordered/proof.rs`](../current/ordered/proof.rs) and
  [`any/ordered/mod.rs`](../any/ordered/mod.rs) hold `ExclusionProof::verify`
  and `find_next_key`.

Three formal modules state the claims, each with the files below. None has an adversary
(`claims/attacker.rs`), a model (`environment/model.rs`) or a search (`environment/extract.rs`): the
claims compare production with production or with terms stated in `claims/terms.rs`.

- [`floor/formal.rs`](../floor/formal.rs) lists the rules a driver of the walk
  follows. Read in full, with [`claims.rs`](../floor/formal/claims.rs), its
  input [`claims/inputs.rs`](../floor/formal/claims/inputs.rs) and its terms
  [`claims/terms.rs`](../floor/formal/claims/terms.rs).
  [`environment/harness.rs`](../floor/formal/environment/harness.rs) is the
  driver `drive`, which calls `new`, `reach`, `decide` and `exhaust` as `any`'s batch does;
  it needs little review because the claim holds for every list of active updates and every stop
  point.
- [`index/formal.rs`](../../index/formal.rs),
  [`claims.rs`](../../index/formal/claims.rs),
  [`claims/inputs.rs`](../../index/formal/claims/inputs.rs) and
  [`claims/terms.rs`](../../index/formal/claims/terms.rs): read in full.
  [`environment/harness.rs`](../../index/formal/environment/harness.rs) holds one
  chain, its inline value in the entry `Slot` and its overflow values in production's overflow map,
  and loops the cursor and iterator over it; it needs little review. It reads the inline value
  through `Cursor::removes_entry` and `Cursor::entry`, which exist only for the formal module,
  before it drops the cursor. The claims take the metrics the cursor updates as their environment.
- [`current/ordered/formal.rs`](../current/ordered/formal.rs),
  [`claims.rs`](../current/ordered/formal/claims.rs),
  [`claims/inputs.rs`](../current/ordered/formal/claims/inputs.rs) and
  [`claims/terms.rs`](../current/ordered/formal/claims/terms.rs), which
  defines an active key and a linked set of updates: read in full.
  [`environment/harness.rs`](../current/ordered/formal/environment/harness.rs)
  runs `ExclusionProof::verify` on each update; it needs little review. The claims take keys as `u64`; review
  the argument in `formal.rs` that they carry over to production's keys, because `verify` and
  `find_next_key` only compare keys before `verify` hands the update to `OperationProof::verify`.

Each module's `fuzz.rs` (feature `fuzzing`) runs its claims on fuzzed inputs, and on the honest
inputs it builds from them (a walk whose hypotheses hold, a linked database), for the fuzz target
[`qmdb_formal`](../../../fuzz/fuzz_targets/qmdb_formal.rs). Each module's `tests.rs` runs
its claims on every small input.

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| The floor a walk reaches lies in `floor..=tip`, at most at the walk's end and at or below every active update it did not decide, no call overflows, and when every active update lies below the end the walk decides exactly the first `Walk::reachable` of them unless a policy stops it | `walk_keeps_floor` | Safety |
| A cursor visits exactly the values `Values` yields, in order, and writes the inline value back | `chain_visits` | Safety |
| A cursor update replaces one value and keeps the rest of the chain | `update_replaces` | Safety |
| A cursor insert past the last value appends and keeps the rest of the chain | `insert_appends` | Safety |
| In a linked database, an update that `ExclusionProof::verify` accepts for a key proves the key is not active | `exclusion_sound` | Safety |
| In a linked, non-empty database, every inactive key is excluded by exactly one active update, if `OperationProof::verify` accepts every active update | `exclusion_complete` | Safety and liveness |

`walk_keeps_floor` states an invariant of every state a driver reaches, so it is safety.
`exclusion_complete` is both: no two updates disagree on whose span holds an absent key (safety),
and an honest prover always finds an update that proves it absent (liveness).

## The floor walk

`drive` runs `Walk::new`, then `reach` and `decide` over any ascending list of active updates at
or above the floor, stopping where `reach` returns `false` or a policy stops at any index, and
`exhaust` once no active update remains below the end. The walk rewrites each decided update at the
tip or deletes its key, so by `walk_keeps_floor` no active update lies below the new floor, which
replay from the floor, pruning and sync rely on. On a window whose active updates all lie below
the end, as `store::Db::walk` reads them, the walk decides exactly what `Walk::reachable` counts
before it reads them, which the assertions `store::Db::walk` makes on `reach` rely on, given that
`fill_from` reads at most as many candidates as the walk has entries. `Walk.lean`
proves what each method guarantees from any walk state, `WalkFloor.lean` composes those lemmas by
induction over the driver's loop, and `WalkReach.lean` relates the loop to `Walk::reachable`.

## The chain of a translated key

The index keys QMDB's snapshot on lossy translated keys, so different keys can share one chain of
locations: the inline value in the map and the overflow values. The claims range over every chain,
so over every way an adversary makes keys collide, and over every number of steps a caller takes
before it updates or inserts, and over every hasher of the overflow map. They compare production's
cursor with production's iterator, so no model of the chain is needed. They call both through the
public traits that callers of the index use: `index::Cursor::{next, update, insert}` for the cursor
and `Iterator::next` for the `Values` that `Unordered::get` returns. Dropping the cursor runs
production's `Drop`, which puts the overflow values the cursor took back in the map, and the claims
read the chain from that map. So whatever keys collide, `Values` yields every location of the
chain (`chain_visits`), and whichever value a caller updates (`update_replaces`) or appends
(`insert_appends`), the rest of the chain is kept.

`IndexModel.lean` describes the overflow map that holds one key's values, `IndexValues.lean` proves
what `Values` yields on it, and `IndexCursor.lean` proves one step of the cursor (`next_at`), the
harness's loops by induction over that step, and what dropping the cursor writes back
(`drop_spec`).

## Exclusion proofs of an ordered database

`ExclusionProof::verify` accepts an update for a key only if the key differs from the update's key
and lies in the cyclic span up to its next key (`commonware_utils::range::contains_cyclic`). Link repair
(`any::batch::repair_links`) writes each update's next key with `find_next_key`, which
`Exclusion.lean` proves returns the cyclic successor among sorted keys. `claims::terms::linked`
says the active keys are strictly ascending and each update's next key is the one
`find_next_key` picks after its own; it is a hypothesis of both exclusion claims. With the Merkle
binding claims of [`Merkle claims`](../../merkle/formal/README.md), `exclusion_sound` means that a
verified exclusion proof implies absence.

## What is not proved

| Gap | Why |
| --- | --- |
| That the loops in `any::batch` and `store::Db::walk` drive the walk by the rules in `floor/formal.rs`, and that `any`'s batch, which reads the active updates in rounds, matches `drive`: `walk_keeps_floor` does not call the public entry points that run the walk, `UnmerkleizedBatch::merkleize` and `merkleize_with` of `qmdb::any::batch` and `qmdb::store::Db::apply_batch` | They are async and not extracted. The fuzz targets `qmdb_any_unordered_operations` and `qmdb_any_ordered_operations` check every commit's floor and the walk's decisions against `storage/fuzz/src/floor.rs`; breaking `Walk::decide` makes them fail. |
| That `active` is the set of active updates (the activity bitmap and index), and replay from the floor itself | Storage code outside the walk, not extracted; `walk_keeps_floor` takes the active updates as an argument. |
| The hash and tree maps behind `IndexEntry` (`unordered.rs`, `ordered.rs`), and the lookup of a translated key in them | The claims run the cursor on the harness's entry `Slot`. |
| `std::collections::HashMap`, which holds the overflow values | Aeneas's model of it is trusted: a list of entries with different keys, on which `get`, `insert` and `remove` compare keys with `==`. The model never runs the hasher and assumes that equal keys hash equally, without which the standard library leaves the map's behavior unspecified, and that allocations succeed. |
| That chains of other translated keys are kept | The harness's overflow map holds the values of one key at most. |
| The index's metrics: that `commonware_runtime::telemetry::metrics::_::deref` (`Registered` to its metric), `prometheus_client::metrics::gauge::_::inc` and `prometheus_client::metrics::gauge::_::dec` return, and what they count | They are abstracted via `-abstract-externals` in `lawful.toml`: the claims hold for all such functions that return on every input. That dropping a metric only unregisters it, which no claim observes, is an audited assumption. |
| That the iterators of the standard library that override `Iterator::fold`, `count` and `take_while` do what the provided methods do | `Walk::reachable` calls them with a closure, so `lawful.toml` inlines the provided methods (`--inline`) in place of any override. The assumption is audited against their documentation; `walk_keeps_floor` relies on it. |
| That `Unordered::get_mut` and `get_mut_or_insert` of the public index types build the cursor the claims drive | Aeneas rejects their cursor type, whose entry `OccupiedEntry` holds a mutable borrow of the map, as a type argument ("this call instantiates a type parameter with a type which contains a mutable borrow"), so `chain_visits`, `update_replaces` and `insert_appends` build the cursor with `Cursor::new` on the harness's entry. |
| Which value production's index callers update: that `any::Db::get_with_loc`, `index_build::find_update_op` and `index_build::update_at_cursor` step to the location whose key matches, and that the snapshot holds one location per active key | The callers choose by reading each location's key from the log, asynchronously. |
| Chains too long to exist in memory | `terms::too_long` excludes them, so the claims' lists stay representable. |
| That `OperationProof::verify` (`commonware_storage::qmdb::current::proof::operation::_::verify`) authenticates an active operation against `root` (and binds its operation and activity bit via `RangeProof::verify`) | `OperationProof::verify` is abstracted via `-abstract-externals` in `lawful.toml` because `RangeProof` carries `Graftable::PendingChunk<D>` (a GAT) and builds a grafted hasher over the bitmap chunk, ops root, and partial/pending chunk digests. The exclusion claims prove `ExclusionProof::verify`'s cyclic-span logic for every `OperationProof::verify` that returns, but do not yet prove `RangeProof::verify` binding. |
| That the batch code calls `find_next_key`, or its streaming form `find_next_key_ascending`, on exactly the active keys, and so keeps the updates linked | The async batch code is not extracted; `linked` is a hypothesis of the exclusion claims. The ordered fuzz target checks it. No claim runs `find_next_key_ascending`; `find_next_key_ascending_matches_binary_search` tests that it returns what `find_next_key` returns. |
| Exclusion proofs of an empty database (`ExclusionProof::Commit`) | The claims build `ExclusionProof::KeyValue` alone. |
