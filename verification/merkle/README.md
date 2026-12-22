# Merkle proofs and keyless QMDB operations, proved in Lean

Production verifies every range of a Merkle structure (MMR or MMB), a single element included,
with [`range_root`](../../storage/src/merkle/proof/range.rs), and multi-proofs with
[`multi_root`](../../storage/src/merkle/proof/multi.rs). The Merkle claims run production's
public verifiers, `Proof::verify_range_inclusion` and `verify_multi_inclusion` of
[`proof.rs`](../../storage/src/merkle/proof.rs), which call `range_root` and `multi_root`
([below](#the-public-verifiers)); `multi_completeness` runs `verify_multi_inclusion` on the honest
multi-proof, whose positions production's `multi_proof_positions` selects, and
`range_completeness` runs production's range prover, `RangePlan::new` and `RangePlan::build` of
`proof.rs`, and the public verifiers `verify_range_inclusion` and `verify_element_inclusion` on
the proof it builds.
Production writes every keyless QMDB operation through
[`frame.rs`](../../storage/src/qmdb/operation/frame.rs); the keyless binding claims run
`verify_range_inclusion` on the encodings it writes. The claims run these functions; how they
are proved is in [`verification/README.md`](../README.md).

## What an auditor reads

The Merkle claims live in [`storage/src/merkle/formal`](../../storage/src/merkle/formal), the
keyless claims in [`storage/src/qmdb/formal`](../../storage/src/qmdb/formal). Both are compiled
only with the `fuzzing` feature. Each follows the layout of
[`verification/README.md`](../README.md#layout-of-a-formal-module).

| File | Holds | Review |
| --- | --- | --- |
| [`merkle/formal/claims.rs`](../../storage/src/merkle/formal/claims.rs) | The Merkle claims, each over a hasher and one input. | All of it. |
| [`merkle/formal/claims/inputs.rs`](../../storage/src/merkle/formal/claims/inputs.rs) | One input struct per Merkle claim: the root and the adversary's proofs, or the honest structure and the selected locations with their elements, or the range. | All of it. |
| [`merkle/formal/claims/terms.rs`](../../storage/src/merkle/formal/claims/terms.rs) | Strict order (`descends`), the hypotheses of `verify_range_binding` (`merkle_preconditions`), what a collision is (`Collision`, `is_collision`), which leaves a claim selects, at strictly ascending locations (`selects`), and whether `==` accepts a digest as equal to itself (`reflexive`). Byte equality (`bytes_eq`, `same`) is the shared [`formal_hash`](../../cryptography/src/formal/environment.rs). | All of it. |
| [`merkle/formal/claims/attacker.rs`](../../storage/src/merkle/formal/claims/attacker.rs) | What the adversary sends: range and multi-proofs as production's verifiers take them (`RangeInclusion`, `MultiInclusion`). | All of it. |
| [`merkle/formal/environment/model.rs`](../../storage/src/merkle/formal/environment/model.rs) | The order by position (`sort_nodes`) of the nodes that production's `range_root` collects from all the leaves; the honest digest at a position among them (`honest_node`), which `range_completeness` gives the prover to read; and the honest multi-proof (`honest_multi_proof`): the digests of those nodes at the positions production's `multi_proof_positions` selects. The completeness claims are stated over them. | All of it. |
| [`merkle/formal/environment/extract.rs`](../../storage/src/merkle/formal/environment/extract.rs) | The searches that find the collisions the claims report. Where two proofs take the same steps, production's own code runs both at once over `Pair`, whose hash operations record the collision; two proofs of one element run the single-element reconstruction of `extract/single.rs` (`root_digest`), which production does not run. | None: a claim returns `true` only if `is_collision` accepts what they find. |
| [`merkle/formal/fuzz.rs`](../../storage/src/merkle/formal/fuzz.rs) | `Claim` and `check`, which run any Merkle claim on production's structures and verifiers; builders of claim inputs from production's proofs and honest structures (`range_claims`, `multi_binding_claims`, `multi_completeness_claim`, `range_completeness_claim`); `multi_completeness_applies` and `range_completeness_applies`; and the comparisons `check_range_verifier` and `check_multi_verifier`. Not extracted. | As tests. |
| [`merkle/formal/tests.rs`](../../storage/src/merkle/formal/tests.rs) | Tests that run `multi_completeness` and `range_completeness` (on every range of small structures) on production's MMR and MMB under both baggings and every inactive-peak count, and `verifiers_agree`, which runs the comparisons and the claims about the verifiers on honest and altered proofs of both. | As tests. |
| [`qmdb/formal/claims.rs`](../../storage/src/qmdb/formal/claims.rs) | The keyless claims, each over one input, after a Merkle hasher for the binding claims. | All of it. |
| [`qmdb/formal/claims/inputs.rs`](../../storage/src/qmdb/formal/claims/inputs.rs) | An operation given by the encodings of its parts (`Operation`, production's `frame::Keyless` over bytes), and one input struct per keyless claim. | All of it. |
| [`qmdb/formal/claims/terms.rs`](../../storage/src/qmdb/formal/claims/terms.rs) | When two operations are the same (`same_operation`) and when two commits show a value codec that is not prefix-free (`prefix_conflict`). | All of it. |
| [`qmdb/formal/claims/attacker.rs`](../../storage/src/qmdb/formal/claims/attacker.rs) | The proofs of operations the adversary sends (`OperationProof`, `LocatedProof`): an operation and production's Merkle `Proof`. | All of it. |
| [`qmdb/formal/environment/harness.rs`](../../storage/src/qmdb/formal/environment/harness.rs) | `variable` and `fixed`, which pass an operation to `frame.rs`'s `keyless_variable` and `keyless_fixed`, the functions production's `write_operation` calls, with a `ByteSink` and with the encoding of each part as its `Part`. | Little. |
| [`qmdb/formal/fuzz.rs`](../../storage/src/qmdb/formal/fuzz.rs) | `Claim` and `check`; the claims' operations from production's (`variable_parts`, `fixed_parts`) and the builders `variable_injective_claim`, `fixed_injective_claim` and `keyless_proof_claims`; and the comparisons `encodes_variable` and `encodes_fixed`. Not extracted. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| Production's public range verifier binds every location it opens, a single element included: it accepts only what `range_root` reconstructs to the root. | `verify_range_binding` | Safety |
| Production's public multi-proof verifier binds every location it selects: it accepts only what `multi_root` reconstructs to the root. | `verify_multi_binding` | Safety |
| Production's public multi-proof verifier accepts the honest multi-proof, the digests of the honest nodes at the positions `multi_proof_positions` selects, with the root `range_root` gives. | `multi_completeness` | Safety and liveness |
| Production's range prover builds a proof of every nonempty range of the honest structure, which production's public range verifier, and for one element `verify_element_inclusion`, accepts with the root `range_root` gives. | `range_completeness` | Safety and liveness |
| Different keyless operations have different encodings. | `variable_injective`, `fixed_injective` | Safety |
| A proof of a keyless operation binds the operation. | `value_binding` | Safety |
| A proof of the last commit binds its metadata and floor, whatever size it claims. | `commit_binding` | Safety |

`multi_completeness` and `range_completeness` are also liveness because they promise that
production returns the honest root or accepts the honest proof, not only that it rejects nothing
wrong.

## What the Merkle claims assume

The hash is not assumed collision resistant: a
binding claim that would fail returns a `Collision`, two different inputs whose digests have the
same bytes under one of `leaf_digest`, `node_digest`, `fold` or `commit`. The claims hold for
every geometry, so for every Merkle family.

- In `multi_completeness` the honest root and nodes are what production's `range_root` of
  `range.rs` gives from all the leaves and no digest: the root it returns for the range of every
  location and the nodes it collects, which are every node of every peak. The honest multi-proof
  (`honest_multi_proof`) holds the digests of those nodes at the positions production's
  `multi_proof_positions` selects, in its order. The claim says that `verify_multi_inclusion`
  accepts that proof with that root. It does not compare either with a definition outside
  production.
- `multi_completeness` returns `true` unchecked if the sorted honest positions do not ascend
  strictly, if `range_root` reports `InvalidSize` or `InvalidProof` (the peaks do not tile the
  leaves, or the honest root does not exist), or if `==` does not accept the honest root as equal
  to itself. The fuzzer asserts with `multi_completeness_applies` that none of these happens on
  production's MMR and MMB, under both baggings and every inactive-peak count. Any other error of
  `range_root` fails the claim, and so does a position `multi_proof_positions` selects that is not
  an honest node's: its proof shows that `multi_proof_positions` selects exactly the nodes
  `multi_root` reads, each once.
- `multi_completeness` holds for every `Family` and `Hasher` whose functions return, every digest
  whose `==` and `as_ref` return and every element whose `as_ref` returns.
- `range_completeness` takes the same honest root and nodes. The prover reads each digest it
  needs from them by position (`honest_node`), so the claim shows that the proof production
  builds from the honest structure's digests is accepted; that production's storage supplies
  those digests is not proved. The claim returns `true` unchecked if the range is empty or not
  within the leaves, if `range_root` reports `InvalidSize` or `InvalidProof`, if the sorted
  honest positions do not ascend strictly, or if `==` does not accept the honest root as equal to
  itself. The fuzzer and the tests assert with `range_completeness_applies` that none of these
  happens on production's MMR and MMB, under both baggings and every inactive-peak count they
  support. Any other error of `range_root`, an error of the prover or a rejection fails the
  claim. `range_completeness` holds for every `Family` and `Hasher` whose functions return.
- `verify_range_binding`, `verify_multi_binding`, `value_binding` and `commit_binding` trust
  nothing about the structure: the leaf counts, inactive peaks, ranges, selected locations,
  indices and roots are the adversary's.
- `verify_range_binding`, `verify_multi_binding`, `value_binding` and `commit_binding` hold for every `Family` and `Hasher` whose
  functions return (the geometry, the iterator `Family::peaks` returns and every hash, including
  the root commitment `root_from_folded_peaks`), every digest whose `==` and `as_ref` return and
  every element whose `as_ref` returns. `==` is not assumed to be byte equality: the claims
  return `true` if the two reconstructed roots that `==` accepted as the root differ in bytes.
  Production's digests compare by bytes. `verify_multi_binding` compares the elements as their
  `as_ref` reads them, which is what the verifier reads.
- `verify_multi_binding` speaks only of a family that keeps `Family`'s promise of at most
  `MAX_PINNED_NODES` peaks at both proofs' leaf counts, as `FamilyNodes::peaks` checks: on a
  family that breaks it, `multi_proof_positions` may panic. At a leaf count that is not valid,
  `FamilyNodes::peaks` and the verifier both reject. The fuzzer asserts the promise on
  production's MMR and MMB (`check_multi_verifier`).
- The claims exclude proofs with `usize::MAX` digests or elements, multi-proofs of
  `usize::MAX / 64` elements or more, whose up to `63 n + 64` digest positions do not fit in
  memory, and structures of more than `usize::MAX / 4` leaves, which cannot exist in memory.

## The public verifiers

`verify_range_binding` and `verify_multi_binding` call production's `Proof::verify_range_inclusion`
and `Proof::verify_multi_inclusion`, and `verify_multi_binding` reads what the verifier passes to
`multi_root` from production's `Proof::multi_inputs`, which `verify_multi_inclusion` calls. The
extraction runs Charon on `commonware-storage` itself (cargo lawful, with the options of the table
`[package.commonware-storage]` of [`lawful.toml`](../../lawful.toml)), from the claims and
`verify_element_inclusion`, with `--cfg lawful`, which leaves out the `tracing::debug!` of
`verify_range_inclusion`. It makes opaque `commonware_codec::Error`, the `Debug`
implementations and the default bodies of `Hasher::root_with_folded_peaks` and
`Family::nodes_to_pin`, which no claim reads: the claims hold for every hasher and family.
cargo lawful declares the standard library items that Aeneas neither extracts nor models as
`opaque` constants in `Gen/TypesExternal.lean` and `Gen/FunsExternal.lean`. A proof holds for
every definition of them, so these files trust nothing; `#check_claims` passing shows that no
claim needs what one of them does.

`FamilyNodes` commits the root with `Hasher::root_from_folded_peaks`, the last step of
`root_with_folded_peaks`, and its `peaks` reject a peak of `2^64` leaves or more and more than
`MAX_PINNED_NODES` peaks, so it returns whenever the hasher and the family do, which is all
`#check_claims` grants.

## The encoding of keyless operations

`frame.rs` writes the tag, then the parts, each by its own codec (`Part`) to a `Sink`. The tags
of all five operation kinds are defined there, and a compile-time assertion checks that they
differ. `variable_injective` and `fixed_injective` assume nothing about the codecs of values and
floors. The one exception `variable_injective` allows, two commits whose metadata encodings are
one a proper prefix of the other, shows that the value codec is not prefix-free, as a failed
binding claim shows a hash collision. The claims exclude parts longer than `usize::MAX / 4`
bytes, which cannot exist in memory.

## What a proof of a keyless operation binds

A keyless database's root is the Merkle root over its encoded operations, hashed as
`qmdb::hasher` does, and production's `qmdb::verify::ProofExt::verify` of one operation is
`verify_range_inclusion` of its encoding. `value_binding` and `commit_binding` call
`verify_range_inclusion` on the variable encoding `frame.rs` writes, for every Merkle hasher,
and combine the binding of the element and the size with the injectivity of the encoding. Their
proofs read a one-element range proof that `range_root` accepts as the single-element proof of
`root_digest` of `extract/single.rs` (`range_root_one` in `Single.lean`), whose search
`extract_root` finds the collision. Both proofs are the adversary's, including the sizes they
claim. For proofs of the last commit at different locations, `extract_root` finds the
collision in the root's commitment to the size.

## How the Rust ties to production

- `FamilyNodes` in `proof.rs` gives the verifiers their geometry and hash: the family's
  `children` and `peaks`, and the hasher's
  `leaf_digest`, `node_digest`, `fold` and `root_from_folded_peaks` (for `commit`).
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
divergence between the proved reconstruction and the rest of the verifier.

## What is not proved

| Gap | Why |
| --- | --- |
| That `verify_element_inclusion` binds its element. | It is `verify_range_inclusion` of one element, which `check_range_verifier` compares on every proof the fuzzer tries; only `range_completeness` calls it, on honest proofs. |
| The geometry: that the family's peaks and children are those of the structure. | Binding holds whatever peaks and children the geometry gives. The fuzzer's comparison of production's verdict with `range_root` covers it. |
| `Hasher`'s byte encodings and `commonware_storage::merkle::hasher::Hasher::root_with_folded_peaks`. | A collision the claims report is of `leaf_digest`, `node_digest`, `fold` or `commit`; with the standard encodings, which prefix positions and commit the leaf count, each is a collision of the underlying hash. `root_with_folded_peaks` is abstracted via `-abstract-externals` in `lawful.toml` because it is only assumed to return on every input; the claims verify root reconstruction directly through `range_root` and `multi_root`. |
| That the proofs production builds from storage (`Mem::range_proof`, `verification::historical_range_proof`, `verification::multi_proof`) read the honest digests. | Storage is not extracted. `range_completeness` runs the range prover they call, `RangePlan::build`, with the honest nodes `range_root` collects, and `multi_completeness` reads those nodes at the positions `multi_proof_positions` selects, which `multi_proof` reads from storage; the fuzzer checks that production accepts the proofs storage builds for every element, a longer range and the multi-proofs it tries. |
| The public keyless encoding, `Write` and `Encode` of `qmdb::keyless::Operation`, which `variable_injective` and `fixed_injective` do not call. | It writes to a `bytes` buffer, which has no Lean model, and maps the parts with the constructor `Encoded`, which Aeneas does not translate. The claims call the `frame.rs` functions it calls; the fuzzer checks that `encode` writes the bytes the harness renders. |
| The public keyless verifier `qmdb::verify::ProofExt::verify`, which `value_binding` and `commit_binding` do not call. | Aeneas does not translate it: `encode_ops` returns `impl ExactSizeIterator` and passes `Encode::encode` as a function, and `qmdb::hasher`'s `Standard` reaches the generic associated type of `commonware_parallel::Strategy`. The claims call the `verify_range_inclusion` it calls, for every hasher, on the bytes `frame.rs` writes. |
| Range verification that collects the proof's nodes. | The verifier claims run `range_root` with `collect` false. `multi_completeness` reads what it collects only for the range of every location with no digest. |
| The codecs of values and floors, and `Operation::encode`. | The keyless claims assume nothing about the codecs; the fuzzer checks that `encode` writes the bytes the harness renders. |
| That a keyless database's root and proofs are built over its operations' variable encodings. | The database is not extracted; the fuzzer runs the binding claims on its proofs. |

## Running it

```sh
verification/merkle/check.sh   # fuzzing of the claims, then cargo lawful: extraction, Lean proofs
```

Beyond `cargo lawful check -p commonware-storage`, it runs the unit tests of `merkle::formal`
and the fuzz targets `proofs_malleability` and `qmdb_keyless_operations` (`FUZZ_SECONDS` each,
60 by default) in the background while the extraction and the Lean build run. `FAST=1 verification/merkle/check.sh` skips the fuzz targets.
Run the full script before each commit. The proofs are in
[`proofs/CommonwareStorage/Merkle`](../proofs/CommonwareStorage/Merkle); for a quick loop on one,
build it in cargo lawful's Lean project, `target/lawful/lean`, with `lake env lean`, and copy it
back.
