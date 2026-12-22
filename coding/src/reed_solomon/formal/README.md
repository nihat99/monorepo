# Reed-Solomon coding scheme, proved in Lean

Production's [`coding/src/reed_solomon.rs`](../../reed_solomon.rs) calls nothing of the formal module.
The claims run a model of it, [`formal/environment/rules.rs`](environment/rules.rs): its `encode`,
`check` and `decode` fix the payload layout, which shards a decode trusts, recomputes or compares, and
what it checks against the commitment, over the trait `Backend` (an erasure code, a shard hash and a
vector commitment).

> [!IMPORTANT]
> **Production's `encode` and `decode` are not proved to match the model.** Only `check` is. What the
> claims say about encoding and decoding is a theorem about the model, not about production. The
> tables [below](#what-is-proved) keep the two apart, and the line `Link to production` of each claim
> says `TESTED ONLY`.

- **`check` is proved.** `check_matches_rules` calls the public `<ReedSolomon<H> as Scheme>::check`
  with the `Sequential` strategy, for every hasher, configuration, commitment, index and chunk, and
  proves that it accepts, records and rejects exactly what the model's `check` does on production's
  hasher and binary Merkle tree.
- **`encode` and `decode` are compared by tests and the fuzzer** ([below](#tests-against-production)),
  on the inputs these run. A bug in production's `encode` or `decode` that no test hits contradicts
  no proof.

Cargo lawful extracts the model and production's `check` from `commonware-coding` itself. The method is
that of [the formal verification guide](../../../../formal/README.md).

## What an auditor reads

Only Rust. Everything added to verify the scheme lives in one module beside production's code,
[`reed_solomon/formal.rs`](../formal.rs), compiled only for tests, the
`fuzzing` feature and `cfg(lawful)`, which cargo lawful sets. Its files follow the [layout](../../../../formal/README.md#layout-of-a-formal-module):

- [`formal/claims.rs`](claims.rs): read all of it. Each claim takes the model, or
  any `Backend` when it holds for every one (`decode_rejects_other_commitments`,
  `decode_rejects_duplicates`), and one struct of [`claims/inputs.rs`](claims/inputs.rs), also read in full;
  [`claims/terms.rs`](claims/terms.rs) says what a hash or commitment collision is and what
  breaking the binding of a commitment is.
- [`formal/claims/attacker.rs`](claims/attacker.rs): read all of it. The shards an adversary hands out
  (`Shards`: any bytes, index and opening) and the values a dishonest encoder commits to
  (`Codeword`).
- [`formal/environment/model.rs`](environment/model.rs): read all of it. It is the instance
  of `Backend` the claims run on:
  - the hash: any `Hash` of the shared hash model
    ([`cryptography/src/formal/environment.rs`](../../../../cryptography/src/formal/environment.rs))
    from shards to a 32-byte digest. It is not assumed collision resistant.
  - `Commitment`: any vector commitment over digests (production's BMT is one). Nothing is assumed:
    not that an honest opening verifies, not that a root binds its digests.
  - `Model::words`: the erasure code as a table of codewords of `n` shards. Encoding originals
    returns the recovery shards of the first codeword that starts with them; recovering from `k`
    shards returns the first codeword through them; both fail without one. Production checks that
    every shard of a codeword it encodes or decodes has one width, so the table need not.
  - `mds`, in [`environment/model/code.rs`](environment/model/code.rs) with the other
    functions on codewords: a decidable check that the table is maximum distance separable (two
    codewords that agree on `k` positions are equal). Every claim about the code takes it as a
    premise.
- [`formal/environment/rules.rs`](environment/rules.rs): read
  all of it beside [`reed_solomon.rs`](../../reed_solomon.rs). It is the model of production's scheme:
  what the claims say about `encode` and `decode` holds for production only as far as the two agree.
- [`formal/environment/production.rs`](environment/production.rs):
  little review. It is the `Backend` of `check_matches_rules`, production's hasher and Merkle tree.
- [`formal/environment/harness.rs`](environment/harness.rs): little review. It checks lists
  of shards for the claims and feeds a byte slice to `encode`.
- [`formal/fuzz.rs`](fuzz.rs) and [`formal/tests.rs`](tests.rs): read as tests; see
  [Tests against production](#tests-against-production).

## What is proved

Every claim about encoding or decoding takes a valid configuration (`0 < min < total`). "Collision" means one the claim names
and checks itself: two different shards with one digest (`hash_collision`), two different digest
vectors with one commitment (`root_collision`), or an opening that verifies a digest other than the
committed one at a position (`binding_broken`, `check_binds`). The commitment's own completeness is
named the same way (`opens`, `unopened`).

### Claims that hold for production

`check_matches_rules` calls production's `check`. `check_binds` is about the model's `check`, on any
hash and vector commitment; `check_matches_rules` proves that production's `check` does the same on
production's hasher and Merkle tree.

| Property | Claims | Kind |
| --- | --- | --- |
| Check binding: two shards that pass `check` at one index against one commitment are equal, unless the commitment opens that index to two digests or the shards collide | `check_binds` | Safety |
| Refinement: on every configuration, commitment, index and chunk, and for every hasher, production's public `check`, with the `Sequential` strategy, accepts exactly what the model's `check` accepts, records the same shard, commitment, index and digest, and rejects for the same reason; a shard count above `u16::MAX` is rejected with `TooManyTotalShards` | `check_matches_rules` | Refinement |

### Claims that hold for the model only

These claims run the model's `encode` or `decode`, which only tests and the fuzzer compare with
production's. They are theorems about `rules.rs`, not about production.

| Property | Claims | Kind |
| --- | --- | --- |
| Completeness: every shard `encode` returns is at its own index and passes `check` there with its own bytes, digest, commitment and index, unless the commitment rejects the opening it made | `encoded_shards_check` | Safety |
| Correctness: any `min` or more distinct shards of an encoding, checked against its commitment, in any order, decode to the data | `encoded_shards_decode` | Safety and liveness |
| Agreement: two sets of shards checked against one commitment never decode to different data, unless the encodings of the two results collide | `decodes_agree` | Safety |
| All or nothing: if one set checked against a commitment decodes to some data, every set of `min` or more distinct shards checked against it decodes to that data, unless one of its shards breaks the binding to that data's encoding | `decoding_is_all_or_nothing` | Safety and liveness |
| Unique commitments: if shards checked against a commitment decode to some data, the commitment is the one `encode` returns for that data, unless the commitment has no opening for a position of that encoding | `decode_commits_canonically` | Safety |
| Malicious encoder: if an encoder commits to any `total` values and hands out their openings, a successful decode of any of them returns data whose encoding is exactly those values, unless they collide; so a commitment to anything else fails, with every original present (re-encode and compare) or not (reconstruct and rebuild the root) | `forged_codeword_fails` | Safety |
| Commitment binding: on every backend, decode under a commitment rejects every set of checked shards holding one checked against another commitment, as the backend's `same` compares them; if all were, the error is `CommitmentMismatch` unless the first shard is wider than any encoding or the code does not support the shard counts | `decode_rejects_other_commitments` | Safety |
| Order independence: decoding a list of checked shards and the list with any two shards exchanged both return the same data or both fail (no premise beyond the configuration); as every reordering is a sequence of exchanges, so do a list and any reordering of it | `decode_ignores_order` | Safety |
| Duplicate rejection: on every backend, a repeated index makes decode fail, so no shard counts twice; when the code supports the shard counts and every shard passes the per-shard checks that come first, the error is `DuplicateIndex` of a repeated index | `decode_rejects_duplicates` | Safety |

`decoding_is_all_or_nothing` is also liveness although its premise is a successful decode: from that
decode it promises `Ok` with the data for every other eligible set, so no set may fail where another
succeeds.

Cargo lawful runs `#check_claims` on the theorems of
[`Holds.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCoding/Holds.lean). Besides one proof file per group of claims, the
Lean holds `Layout` (prefix, padding and canonical width:
`extract_data` inverts `prepare_data`), `ModelSpec` (the model and the harness), `Collect` and
`Steps` (every loop of decode), `Decode`, `DecodeMain` and `Complete` (what a successful decode
establishes, and when decode succeeds) and `Encode`.

## The algebraic assumption

The proofs do not depend on the Reed-Solomon algebra. The
[claims about the codec](../../../../cryptography/src/reed_solomon/formal/README.md) prove that the
coders of both rates with the `Scalar` engine restore the originals from any sufficient set of shards;
`Encoder` and `Decoder`, which the scheme uses, choose the rate and a SIMD engine and are only
tested. The proofs here hold for every table of codewords that passes `mds`. The assumption that connects them to
production is: **production's codec behaves as a lookup in such a table**, namely for each shard
width it is a systematic code over `GF(2^16)^(w/2)` in which `k` positions determine a codeword and
every `k` values lie on one, its `encode` returns the recovery shards of the codeword with the given
originals, and its `recover` returns the codeword through the given `k` shards. Reed-Solomon has
these properties; every run of production's codec is then a run on the table of the codewords it
touches. The tests check it on production's codec (below).

A symbolic instance (free terms) cannot model this: a code whose `k` positions determine `n` shards
needs an equational theory, and a malicious encoder commits to `n` values on no codeword. The table
keeps the trusted statement to one decidable predicate on concrete data.

## Tests against production

Of `reed_solomon.rs` the proofs cover `Scheme::check` alone. The rest is tested: `encode` and `decode`,
their striped, parallel codec, `H::hash_many`, and the BMT. [`formal/fuzz.rs`](fuzz.rs) holds
the production environment (SHA-256, the production BMT and tables of production Reed-Solomon
codewords, on which `mds` holds), a `Claim` enum with one variant per input, `check`, which runs
the claims of a `Claim`, and builders of honest inputs. Its `fuzz` runs every claim on an honest
encoding and a tampered one drawn from the fuzzer's bytes, compares the model's decode with
production's, and, with the `arbitrary` feature, runs `check` on an arbitrary `Claim`. The tests in
[`formal/tests.rs`](tests.rs) run every claim through `check` on every set of shards, check
that the model commits exactly like production's `encode` (same root and chunks), and run
production's `decode` beside the model's on honest and tampered codewords for every set of shards,
requiring the same result. `minifuzz_claims` runs `fuzz`.

## What is not proved

| Gap | Why |
| --- | --- |
| That production's `Scheme::encode` and `Scheme::decode` do what the model's `encode` and `decode` do. The claims about them hold for `rules.rs`, which production does not call; only the tests and the fuzzer compare the two. | `lawful.toml` keeps production's `encode`, `decode`, `prepare_data` and `striped` opaque. `ReedSolomon` fixes production's backend, so a claim through it could not range over every MDS code and commitment. It would need the striped codec and the BMT as abstract externals, and an MDS premise on the abstract codec that each claim checks on the inputs its run hands the codec, since `#check_claims` assumes only that functions return. `striped` runs thread-local coders over the engines of `commonware_cryptography::reed_solomon`. |
| `commonware_storage::bmt::_::verify_element_inclusion`, the BMT's verifier: that it returns on every input, and what it accepts. | An abstract external of `check_matches_rules` (`-abstract-externals` in `lawful.toml`). That it returns and is deterministic is an audited assumption. The claim holds for every such function: production's `check` and the model's pass it the same arguments. |
| That production's codec is the MDS code the table models. | The algebraic assumption above. It is tested here, and proved for the coders of each rate with the `Scalar` engine only, not for `Encoder`, `Decoder` or a decode with a `Plan`, which the scheme runs. |
| Collision resistance of `H`, and completeness and binding of the BMT. | Not assumed: the claims name the collisions instead. A BMT target could discharge `root_collision` and `binding_broken` as collisions of `H`. |
| The rest of `reed_solomon.rs`: striping, tiling, thread-local coders, `check_many`, the codec of `Chunk`, and `check` with a strategy other than `Sequential`. | Not modeled; tested. `check_many` calls the same `check_chunk` as `check`. |
| That production compares commitments as the model's `Backend::same` does. | `decode_rejects_other_commitments` and `decode_rejects_duplicates` hold for every backend, so they call a shard foreign when `same` says so; production's decode uses `==` on digests. |
| Encoding succeeds for every payload within the limits. | The claims say what happens when it does; liveness of `encode` is not claimed. |
