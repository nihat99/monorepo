# Merkle proofs and keyless QMDB operations, proved in Lean

The Merkle claims run production's public verifiers and range prover on every Merkle structure (MMR or
MMB): `Proof::verify_range_inclusion`, `Proof::verify_element_inclusion`,
`Proof::verify_multi_inclusion`, `multi_proof_positions`, `RangePlan::new` and `RangePlan::build` of
[`proof.rs`](../proof.rs), which has no difference from upstream. `multi_completeness` runs
`verify_multi_inclusion` on the honest multi-proof, whose positions `multi_proof_positions` selects.
`range_completeness` runs the range prover, and `verify_range_inclusion` and
`verify_element_inclusion` on the proof it builds.

The claims are stated with a reconstruction of the root that production does not run, `range_root` of
[`environment/proof/range.rs`](environment/proof/range.rs). [Below](#the-public-verifiers) is how it
relates to the verifiers.

Production writes every keyless QMDB operation through
[`Operation::write`](../../qmdb/keyless/operation/mod.rs); the keyless binding claims call
`ProofExt::verify` on the operations. How the claims are proved is in
[`formal/README.md`](../../../../formal/README.md).

## What an auditor reads

The Merkle claims live in [`storage/src/merkle/formal`](.), the
keyless claims in [`storage/src/qmdb/formal`](../../qmdb/formal). Both are compiled
only with the `fuzzing` feature and `cfg(lawful)`, which cargo lawful sets. Each follows the layout of
[`formal/README.md`](../../../../formal/README.md#layout-of-a-formal-module).

| File | Holds | Review |
| --- | --- | --- |
| [`merkle/formal/claims.rs`](claims.rs) | The Merkle claims, each over a hasher and one input. | All of it. |
| [`merkle/formal/claims/inputs.rs`](claims/inputs.rs) | One input struct per Merkle claim: the root and the adversary's proofs, or the honest structure and the selected locations with their elements, or the range. | All of it. |
| [`merkle/formal/claims/terms.rs`](claims/terms.rs) | Strict order (`descends`), the hypotheses of `verify_range_binding` (`merkle_preconditions`), what a collision is (`Collision`, `is_collision`), which leaves a claim selects, at strictly ascending locations (`selects`), and whether `==` accepts a digest as equal to itself (`reflexive`). Byte equality (`bytes_eq`, `same`) is the shared [`formal_hash`](../../../../cryptography/src/formal/environment.rs). | All of it. |
| [`merkle/formal/claims/attacker.rs`](claims/attacker.rs) | What the adversary sends: range and multi-proofs as production's verifiers take them (`RangeInclusion`, `MultiInclusion`). | All of it. |
| [`merkle/formal/environment/model.rs`](environment/model.rs) | The order by position (`sort_nodes`) of the nodes that `range_root` collects from all the leaves; the honest digest at a position among them (`honest_node`), which `range_completeness` gives the prover to read; and the honest multi-proof (`honest_multi_proof`): the digests of those nodes at the positions production's `multi_proof_positions` selects. The completeness claims are stated over them. | All of it. |
| [`merkle/formal/environment/proof.rs`](environment/proof.rs) | `FamilyNodes`, the geometry and the hash operations of a family and production's `Standard` hasher, whose collisions the binding claims report; and `multi_inputs`, what a multi-proof gives `multi_root`. | All of it. |
| [`proof/element.rs`](environment/proof/element.rs), [`proof/range.rs`](environment/proof/range.rs) | The trait `Nodes`, the folding of the peaks (`fold_peaks`) and `range_root`, which gives the root and the nodes from all the leaves: the honest root of the completeness claims. | All of it. |
| [`proof/multi.rs`](environment/proof/multi.rs) | `multi_root`, the root that a multi-proof gives. `verify_multi_binding` uses it between the verifier and the collision. | Little: a claim returns `true` only if `is_collision` accepts the result. |
| [`merkle/formal/environment/extract.rs`](environment/extract.rs) | The searches that find the collisions the claims report. Where two proofs take the same steps, the reconstruction runs both at once over `Pair`, whose hash operations record the collision; two proofs of one element run the single-element reconstruction of `extract/single.rs` (`root_digest`), which production does not run. | None: a claim returns `true` only if `is_collision` accepts what they find. |
| [`merkle/formal/fuzz.rs`](fuzz.rs) | `Claim` and `check`, which run any Merkle claim on production's structures and verifiers; builders of claim inputs from production's proofs and honest structures (`range_claims`, `multi_binding_claims`, `multi_completeness_claim`, `range_completeness_claim`); `multi_completeness_applies` and `range_completeness_applies`; and the comparisons `check_range_verifier` and `check_multi_verifier`. Not extracted. | As tests. |
| [`merkle/formal/tests.rs`](tests.rs) | Tests that run `multi_completeness` and `range_completeness` (on every range of small structures) on production's MMR and MMB under both baggings and every inactive-peak count, and `verifiers_agree`, which runs the comparisons and the claims about the verifiers on honest and altered proofs of both. | As tests. |
| [`qmdb/formal/claims.rs`](../../qmdb/formal/claims.rs) | The keyless claims, each over one input, after a Merkle hasher for the binding claims. | All of it. |
| [`qmdb/formal/claims/inputs.rs`](../../qmdb/formal/claims/inputs.rs) | An operation given by the encodings of its parts (`Operation` with raw value bytes and a `u64` floor), and one input struct per keyless claim. | All of it. |
| [`qmdb/formal/claims/terms.rs`](../../qmdb/formal/claims/terms.rs) | When two operations are the same (`same_operation`) and when two commits show a value codec that is not prefix-free (`prefix_conflict`). | All of it. |
| [`qmdb/formal/claims/attacker.rs`](../../qmdb/formal/claims/attacker.rs) | The proofs of operations the adversary sends (`OperationProof`, `LocatedProof`): an operation and production's Merkle `Proof`. | All of it. |
| [`qmdb/formal/environment/harness.rs`](../../qmdb/formal/environment/harness.rs) | `variable` and `fixed`, which call production's `Write` implementation with raw value encodings. | Little. |
| [`qmdb/formal/fuzz.rs`](../../qmdb/formal/fuzz.rs) | `Claim` and `check`; the claims' operations from production's (`variable_parts`, `fixed_parts`) and the builders `variable_injective_claim`, `fixed_injective_claim` and `keyless_proof_claims`; and the comparisons `encodes_variable` and `encodes_fixed`. Not extracted. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| Production's public range verifier binds every location it opens, a single element included: two accepted proofs that give different elements at one location yield a hash collision, unless `==` on digests accepts two different roots. | `verify_range_binding` | Safety |
| Production's public multi-proof verifier binds every location it selects: two accepted multi-proofs that give different elements at one location yield a hash collision, unless `==` on digests accepts two different roots. | `verify_multi_binding` | Safety |
| Production's public multi-proof verifier accepts the honest multi-proof, the digests of the honest nodes at the positions `multi_proof_positions` selects, with the root `range_root` gives. | `multi_completeness` | Safety and liveness |
| Production's range prover builds a proof of every nonempty range of the honest structure, which production's public range verifier, and for one element `verify_element_inclusion`, accepts with the root `range_root` gives. | `range_completeness` | Safety and liveness |
| Different keyless operations have different encodings. | `variable_injective`, `fixed_injective` | Safety |
| A proof of a keyless operation binds the operation. | `value_binding` | Safety |
| A proof of the last commit binds its metadata and floor, whatever size it claims. | `commit_binding` | Safety |

`multi_completeness` and `range_completeness` are also liveness because they promise that
production accepts the honest proof, not only that it accepts nothing wrong.

## What the Merkle claims assume

The hash is not assumed collision resistant: a
binding claim that would fail returns a `Collision`, two different inputs whose digests have the
same bytes under one of `leaf_digest`, `node_digest`, `fold` or `commit`. The claims hold for
every family whose peaks tile the leaves, so for every Merkle family, and for production's `Standard`
hasher over every cryptographic `Hasher` and both baggings.

- In `multi_completeness` the honest root and nodes are what `range_root` gives from all the leaves
  and no digest: the root it returns for the range of every location and the nodes it collects, which
  are every node of every peak. The honest multi-proof (`honest_multi_proof`) holds the digests of
  those nodes at the positions production's `multi_proof_positions` selects, in its order. The claim
  says that production's `verify_multi_inclusion` accepts that proof with that root.
- `multi_completeness` returns `true` unchecked if the sorted honest positions do not ascend
  strictly, if `range_root` reports `InvalidSize` or `InvalidProof` (the peaks do not tile the
  leaves, or the honest root does not exist), or if `==` does not accept the honest root as equal
  to itself. The fuzzer asserts with `multi_completeness_applies` that none of these happens on
  production's MMR and MMB, under both baggings and every inactive-peak count. Any other error of
  `range_root` fails the claim, and so does a position `multi_proof_positions` selects that is not
  an honest node's: its proof shows that `multi_proof_positions` selects exactly the nodes
  that the reconstruction reads, each once.
- `multi_completeness` holds for every `Family` and cryptographic `Hasher` whose functions return,
  every digest whose `==` and `as_ref` return and every element whose `as_ref` returns.
- `range_completeness` takes the same honest root and nodes. The prover reads each digest it
  needs from them by position (`honest_node`), so the claim shows that the proof production
  builds from the honest structure's digests is accepted; that production's storage supplies
  those digests is not proved. The claim returns `true` unchecked if the range is empty or not
  within the leaves, if `range_root` reports `InvalidSize` or `InvalidProof`, if the sorted
  honest positions do not ascend strictly, or if `==` does not accept the honest root as equal to
  itself. The fuzzer and the tests assert with `range_completeness_applies` that none of these
  happens on production's MMR and MMB, under both baggings and every inactive-peak count they
  support. Any other error of `range_root`, an error of the prover or a rejection fails the
  claim. `range_completeness` holds for every `Family` and cryptographic `Hasher` whose functions
  return.
- `verify_range_binding`, `verify_multi_binding`, `value_binding` and `commit_binding` trust
  nothing about the structure: the leaf counts, inactive peaks, ranges, selected locations,
  indices and roots are the adversary's.
- These four claims hold for every `Family` and cryptographic `Hasher` whose functions return (the
  geometry, the iterator `Family::peaks` returns and every hash), every digest whose `==` and
  `as_ref` return and every element whose `as_ref` returns. `==` is not assumed to be byte equality:
  the claims return `true` if the two reconstructed roots that `==` accepted as the root differ in bytes.
  Production's digests compare by bytes. `verify_multi_binding` compares the elements as their
  `as_ref` reads them, which is what the verifier reads.
- The same four claims return `true` unchecked if the family does not give peaks that tile the leaves
  at both proofs' leaf counts, or gives more than `MAX_PINNED_NODES` (`FamilyNodes::peaks` and
  `valid_peaks`). `Family` promises such peaks at every valid leaf count. On a family that breaks the
  promise, `multi_proof_positions` may panic. The fuzzer asserts the bound on the number of peaks on
  production's MMR and MMB (`check_multi_verifier`).
- `verify_multi_binding` returns `true` unchecked if the positions that `multi_proof_positions`
  selects do not ascend strictly.
- The claims exclude proofs with `usize::MAX` digests or elements, multi-proofs of
  `usize::MAX / 64` elements or more, whose up to `63 n + 64` digest positions do not fit in
  memory, and structures of more than `usize::MAX / 4` leaves, which cannot exist in memory.

## The public verifiers

The claims call production's `Proof::verify_range_inclusion`, `Proof::verify_element_inclusion` and
`Proof::verify_multi_inclusion`. Production rebuilds the root of a range proof in
`Proof::reconstruct_root_inner` and that of a multi-proof in `Subtree::reconstruct_multi` and
`Hasher::root`. The claims reason about the same roots with `range_root` and `multi_root` of
[`environment/proof`](environment/proof), and Lean lemmas relate the two:

- [`RangeBridge.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareStorage/Merkle/RangeBridge.lean):
  on a nonempty range, `verify_range_inclusion` accepts exactly the roots that `==` matches with the one
  `range_root` gives.
- [`MultiBridge.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareStorage/Merkle/MultiBridge.lean):
  `verify_multi_inclusion` accepts only if `multi_root` gives a root that `==` matches. It accepts
  every such proof whose listed digests equal the rebuilt ones, which production compares and
  `multi_root` does not. The honest multi-proof is one.
- [`HashRoot.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareStorage/Merkle/HashRoot.lean):
  `Hasher::root` and `Hasher::root_with_folded_peaks` of `Standard` return the `commit` of the
  `fold_peaks` of `FamilyNodes`.

Cargo lawful extracts `commonware-storage` itself, with the options of the table
`[package.commonware-storage]` of [`lawful.toml`](../../../../lawful.toml):

- `--tracing-off` extracts the crate as if the events of the `tracing` crate were disabled at compile
  time, as its feature `max_level_off` does. So the `tracing::debug!` event by which
  `verify_range_inclusion` logs why it rejects a proof is not in the extraction. That the event changes
  nothing the claims observe is an audited assumption.
- `--keep-called-closures` keeps the closure `push_peak` of `reconstruct_root_inner` as a function,
  because `reconstruct_root_inner` calls it itself.
- `commonware_codec::Error`, the `Debug` and `Display` implementations, the batched hashing of
  `Standard` and the default body of `Family::nodes_to_pin` are opaque. No claim reads them.

cargo lawful declares the standard library items that Aeneas neither extracts nor models as
`opaque` constants in `Gen/TypesExternal.lean` and `Gen/FunsExternal.lean`. A proof holds for
every definition of them, so these files trust nothing; `#check_claims` passing shows that no
claim needs what one of them does.

`FamilyNodes::peaks` rejects a peak of `2^64` leaves or more and more than `MAX_PINNED_NODES` peaks, so
it returns whenever the hasher and the family do, which is all `#check_claims` grants.

## The encoding of keyless operations

The claims call production's fixed and variable encoders on values represented by their
encoded bytes. The floor uses the production location codec. The one exception `variable_injective` allows, two commits whose metadata encodings are
one a proper prefix of the other, shows that the value codec is not prefix-free, as a failed
binding claim shows a hash collision. The claims exclude parts longer than `usize::MAX / 4`
bytes, which cannot exist in memory.

## What a proof of a keyless operation binds

A keyless database's root is the Merkle root over its encoded operations, hashed as
`qmdb::hasher` does, and production's `qmdb::verify::ProofExt::verify` of one operation is
`verify_range_inclusion` of its encoding. `value_binding` and `commit_binding` call
`ProofExt::verify` on the operations for every cryptographic hasher,
and combine the binding of the element and the size with the injectivity of the encoding. Their
proofs read a one-element range proof that `range_root` accepts as the single-element proof of
`root_digest` of `extract/single.rs` (`range_root_one` in `Single.lean`), whose search
`extract_root` finds the collision. Both proofs are the adversary's, including the sizes they
claim. For proofs of the last commit at different locations, `extract_root` finds the
collision in the root's commitment to the size.

## How the Rust ties to production

- `FamilyNodes` in `environment/proof.rs` gives `range_root` and `multi_root` production's geometry and
  hash: the family's `children` and `peaks`, and the hasher's `leaf_digest`, `node_digest` and `fold`.
  Its `commit` hashes what `Hasher::root_with_folded_peaks` hashes, as `HashRoot.lean` proves.
- `check_range_verifier` checks that production's `verify_range_inclusion` accepts a proof
  exactly when `range_root` gives the root, and that for one element `verify_element_inclusion`
  gives the same verdict.
- `check_multi_verifier` checks that production's `verify_multi_inclusion` accepts exactly when
  `multi_root` gives the root over the digest positions `multi_proof_positions` reads, and that
  the family keeps its promise of at most `MAX_PINNED_NODES` peaks.
- `encodes_variable` and `encodes_fixed` check that production's `encode` writes the bytes
  the harness renders.

## Fuzzing

Each formal module's `fuzz.rs` has a `Claim` enum with one variant per input struct, and
`check`, which runs the claim on production's nodes. The fuzz targets build the inputs from
production's structures and proofs and from the adversary's changes to them.

`range_claims` takes the leaves of an MMR or MMB, the honest range proof of some of its
elements and an adversarial range proof, and gives `verify_range_binding` at every location both
ranges hold.

The fuzz target `proofs_malleability` checks, for every single element and for one longer range
of every structure it builds, under every bagging and inactive-peak count it supports, that
`range_completeness` holds and applies (`range_completeness_claim`,
`range_completeness_applies`), that production accepts the honest proof, that
`check_range_verifier` agrees on both proofs, and that every claim of `range_claims` holds. The adversary's proof is the honest proof, the honest proof
with an element changed, the proof with its inactive peaks changed, or a byte-mutated proof, and
the target asserts that production accepts only the honest one. For multi-proofs it checks
`multi_completeness` (`multi_completeness_claim`) under every bagging and inactive-peak count it
supports, where `multi_completeness_applies`;
`check_multi_verifier` on the honest proof, which production must accept, on locations that
repeat or descend, which production must reject, and on mutated proofs; and
`verify_multi_binding` (`multi_binding_claims`) at every selected location, against the proof
with that element changed, a proof of that location alone and each mutated proof, under the same
root.

The fuzz target `qmdb_keyless_operations` checks `encodes_variable`, `encodes_fixed`,
`variable_injective` and `fixed_injective` on every pair of its operations, and
`value_binding` and `commit_binding` (`keyless_proof_claims`) on single-operation proofs from
the database against an operation that differs from the proved one.

With SHA-256, a failed claim would exhibit a SHA-256 collision; a failed comparison would be a
divergence between the reconstruction and the verifier.

## What is not proved

| Gap | Why |
| --- | --- |
| That `verify_element_inclusion` binds its element. | It is `verify_range_inclusion` of one element, which `check_range_verifier` compares on every proof the fuzzer tries; only `range_completeness` calls it, on honest proofs. |
| The geometry: that the family's peaks and children are those of the structure. | Binding holds whatever peaks and children the geometry gives. The fuzzer compares production's verdict with `range_root` on the structures it builds. |
| That the root production's structures compute (`Mem::root` and the persisted structures) is the one `range_root` gives. | The structures are not extracted. The completeness claims take the honest root from `range_root`. `check_range_verifier` compares the two on the honest proofs of the structures the fuzzer builds. |
| `Hasher`'s byte encodings. | A collision the claims report is of `leaf_digest`, `node_digest`, `fold` or `commit`. Each is a collision of the underlying hash because the encodings of `Standard` prefix positions and commit the leaf count; no claim states that. |
| Hashers other than `Standard`, and the batched hashing of `Standard` (`node_digest_many`, `leaf_digests`). | The claims take a `Standard` hasher. The batched functions are opaque, and the verifiers do not call them. |
| The `tracing` event on a rejected proof. | `--tracing-off` leaves it out of the extraction ([above](#the-public-verifiers)). |
| That the proofs production builds from storage (`Mem::range_proof`, `verification::historical_range_proof`, `verification::multi_proof`) read the honest digests. | Storage is not extracted. `range_completeness` runs the range prover they call, `RangePlan::build`, with the honest nodes `range_root` collects, and `multi_completeness` reads those nodes at the positions `multi_proof_positions` selects, which `multi_proof` reads from storage; the fuzzer checks that production accepts the proofs storage builds for every element, a longer range and the multi-proofs it tries. |
| Range verification that collects the proof's nodes (`verify_range_inclusion_and_extract_digests`) or takes pinned nodes. | No claim calls it. `range_root` collects nodes for the completeness claims only. |
| The application codec for values and metadata. | The keyless claims assume nothing about the codecs; the fuzzer checks that `encode` writes the bytes the harness renders. |
| That a keyless database's root and proofs are built over its operations' variable encodings. | The database is not extracted; the fuzzer runs the binding claims on its proofs. |
