# SAKE's public steps, proved in Lean

Three SAKE claims call production's public steps `listen_start`, `dial_start` and `dial_end` of
[`cryptography/src/handshake/sake/protocol.rs`](../../cryptography/src/handshake/sake/protocol.rs),
with `Context::new`, and through them the steps of
[`rules.rs`](../../cryptography/src/handshake/sake/rules.rs) with the BLAKE3 and X25519 instance
`Scheme`. cargo lawful extracts them from `commonware-cryptography` itself, with the options of
the table `[package.commonware-cryptography]` of [`lawful.toml`](../../lawful.toml), and proves them for every implementation of the BLAKE3,
X25519 and codec functions they reach that returns. The other SAKE claims, about the steps of
`rules.rs` on symbolic and hashed instances, are in [`verification/sake`](../sake/README.md).
[`verification/README.md`](../README.md) describes the method.

## What an auditor reads

The claims live in the SAKE formal module, whose files [`verification/sake`](../sake/README.md)
lists. For these three, an auditor reads:

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](../../cryptography/src/handshake/sake/formal/claims.rs) | `listen_draws_after_verifying`, `listen_accepts_only` and `dial_accepts_only`, compiled only in `commonware-cryptography`. | All of them. |
| [`claims/inputs.rs`](../../cryptography/src/handshake/sake/formal/claims/inputs.rs) | `Peer` (what `Context::new` takes, with participants for the signer and the expected peer), `SynFields`, `SynAckFields`, and the inputs `Listen` and `Dial`. | All of it. |
| [`claims/terms.rs`](../../cryptography/src/handshake/sake/formal/claims/terms.rs) | `within` and `signs_as`. | All of them. |
| [`environment/model/public.rs`](../../cryptography/src/handshake/sake/formal/environment/model/public.rs) | The signer `Participant`, its `Key` and `Sig`: a signature names its signer and verifies under exactly that participant's key, whatever the message. The random number generators `Zeros` and `Refuses`, which panics when used. | All of it: these are the assumptions. |
| [`environment/harness.rs`](../../cryptography/src/handshake/sake/formal/environment/harness.rs) | `public_context`, `syn` and `syn_ack`, which build what the public steps take, and `rejects_syn` and `rejected_alike`, which read their errors. | Little. |
| [`formal/fuzz.rs`](../../cryptography/src/handshake/sake/formal/fuzz.rs) and [`formal/tests.rs`](../../cryptography/src/handshake/sake/formal/tests.rs) | `honest_public`, the inputs from an honest handshake; `public_claims_hold_on_honest_and_rejected_messages`. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| A listener draws its ephemeral secret only after the dialer's signature verifies: a `Syn` that `listen_start` rejects for its timestamp or signature is rejected the same way when the random number generator panics | `listen_draws_after_verifying` | Safety |
| `listen_start` accepts only a `Syn` whose timestamp is in the accepted range and whose signature verifies under the expected dialer's key; `dial_end`, after `dial_start`, accepts only such a `SynAck` of the expected listener | `listen_accepts_only`, `dial_accepts_only` | Safety |

## The externals

Extraction makes the functions of BLAKE3 transcripts (`Transcript::new`, `fork`, `commit`,
`summarize`, `Summary`'s `as_ref` and `==`), of X25519 (`SecretKey::public`, `Scheme`'s
`exchange`, `Secret::new`, `EphemeralPublicKey::clone`), of the codec (`Encode::encode`,
`Modes::new`, `Mode::from`) and `Version::namespace` and `Signer::from_seed` the fields of a
structure `Externals` (the `-abstract-externals` of that table), which every claim takes as an
argument.
`#check_claims` grants only that each field returns, so the claims hold for every implementation
that returns: an implementation that ignores its input, or two transcripts that collide, are
included. The random number generator is the claim's own, so the draw that `SecretKey::new` makes
through x25519-dalek's `random_from_rng` is extracted, and `Refuses` panics in Lean as in Rust.

`Signer` requires `Random`, whose `impl CryptoRng` argument Aeneas cannot translate with its
`Error = Infallible` bound; the extraction hides the trait (`--hide-traits`), which no claim
calls. The production changes for the extraction are: the fields of `Syn` and `SynAck` are
`pub(super)`, so the claims build messages; `EphemeralPublicKey` derives `Clone`; and the SAKE
formal module compiles under `cfg(lawful)`.

## What is not proved

| Gap | Why |
| --- | --- |
| Which transcript a signature covers. | `Sig` names only its signer, and the transcript is an external. `dial_accepts_only` therefore says less than the claim of the same name over `rules.rs` did: not that the listener's signature covers a transcript that extends the dialer's. The claims about runs in [`verification/sake`](../sake/README.md) state it over terms. |
| `listen_end`, and what the steps compute: transcripts, confirmations, the secret. | They are externals here; the claims about runs state them over terms. |
| BLAKE3, X25519, the codec and the identity signatures. | They are externals, and `Participant` stands for the signer. |
| Time. | Timestamps are input numbers. |

## Running it

`sh verification/sake_public/check.sh` runs the SAKE tests and
`cargo lawful check -p commonware-cryptography`, which proves these claims with the proofs of
[`proofs/CommonwareCryptography/SakePublic`](../proofs/CommonwareCryptography/SakePublic), and
every other claim of the crate. `FAST=1` skips the Rust tests.
