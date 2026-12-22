# SAKE's public steps, proved in Lean

Seven SAKE claims call production's public steps `dial_start`, `listen_start`, `dial_end` and
`listen_end` of
[`cryptography/src/handshake/sake/protocol.rs`](../protocol.rs),
with `Context::new` (over `Version::V0`, `Version::V1` and `Version::V2`, `Names`, `X25519` and
`Blake3`), and four of them compare those steps directly against the abstract steps of
[`rules.rs`](environment/rules.rs) instantiated with
production's BLAKE3 transcript and X25519 key exchange (`Scheme`). cargo lawful extracts them from
`commonware-cryptography` itself, with the options of the table
`[package.commonware-cryptography]` of [`lawful.toml`](../../../../../lawful.toml), and proves them for
every implementation of the BLAKE3, X25519 and codec functions they reach that returns. The other
SAKE claims, about the steps of `rules.rs` on symbolic and hashed instances, are in
[`SAKE model`](README.md). [`formal/README.md`](../../../../../formal/README.md) describes the
method.

## What an auditor reads

The claims live in the SAKE formal module, whose files [`SAKE model`](README.md)
lists. For these seven, an auditor reads:

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](claims.rs) | `listen_draws_after_verifying`, `listen_accepts_only`, `dial_accepts_only`, and the four refinement claims `dial_start_matches_rules`, `listen_start_matches_rules`, `dial_end_matches_rules`, `listen_end_matches_rules`. | All of them. |
| [`claims/inputs.rs`](claims/inputs.rs) | `Peer` (what `Context::new` and `Names::new` take, with participants for the signer and the expected peer), `SynFields`, `SynAckFields`, and the inputs `Listen`, `Dial` and `ListenEnd`. | All of it. |
| [`claims/terms.rs`](claims/terms.rs) | `within` and `signs_as`. | All of them. |
| [`environment/model/public.rs`](environment/model/public.rs) | The signer `Participant`, its `Key` and `Sig`, the random number generators `Zeros` and `Refuses` (which panics when used), and `Scheme` (production's BLAKE3 transcript and X25519 KEM instantiating `rules`). | All of it: these are the assumptions. |
| [`environment/harness.rs`](environment/harness.rs) | `public_context`, `names`, `syn`, `syn_ack`, `rules_syn`, `rules_syn_ack`, `rejects_syn`, `rejected_alike`, `same_summary`, `same_transcript`, `same_epk`, `same_rejection`. | Little. |
| [`formal/fuzz.rs`](fuzz.rs) and [`formal/tests.rs`](tests.rs) | `honest_public`, the inputs from an honest handshake; `public_claims_hold_on_honest_and_rejected_messages`. | As tests. |

## What is proved

Every claim in this table calls production's functions.

| Property | Claims | Kind |
| --- | --- | --- |
| A listener draws its ephemeral secret only after the dialer's signature verifies: a `Syn` that `listen_start` rejects for its timestamp or signature is rejected the same way when the random number generator panics | `listen_draws_after_verifying` | Safety |
| `listen_start` accepts only a `Syn` whose timestamp is in the accepted range and whose signature verifies under the expected dialer's key; `dial_end`, after `dial_start`, accepts only such a `SynAck` of the expected listener | `listen_accepts_only`, `dial_accepts_only` | Safety |
| Production's `dial_start`, `listen_start`, `dial_end` and `listen_end` (over `V0`, `V1` and `V2`, `X25519` and `Blake3`) produce the same state, messages, transcripts and rejection reasons as `rules` instantiated with `Scheme` | `dial_start_matches_rules`, `listen_start_matches_rules`, `dial_end_matches_rules`, `listen_end_matches_rules` | Refinement |

## The externals

Extraction makes the functions of BLAKE3 transcripts (`Transcript::new`, `fork`, `append`,
`flush`, `summarize`, `Summary::as_ref`, `Summary::eq`), of X25519 and `MaybeUninit`
(`MaybeUninit::new`, `MaybeUninit::assume_init_ref`, `PublicKey::from`, `X25519::decapsulate`,
`EphemeralPublicKey::clone`), of protocol encoding (`Version::namespace`,
`From<Version> for Mode::from`), and of the codec (`Encode::encode`, `Modes::new`) the fields of a
structure `Externals` (the `-abstract-externals` of `[package.commonware-cryptography]` in
`lawful.toml`), which every claim takes as an argument. `Transcript::commit`, `Secret::new`, and
`Secret::expose` are extracted transparently. `#check_claims` grants only that each field returns, so the claims hold
for every implementation that returns: an implementation that ignores its input, or two transcripts
that collide, are included. The random number generator is the claim's own, so the draw that
`X25519::generate` makes through x25519-dalek's `random_from_rng` is extracted, and `Refuses`
panics in Lean as in Rust.

Dropping a `Secret` or an `EphemeralSecret` of x25519-dalek wipes its memory. `-assume-pure-drop`
makes these drops do nothing in the extraction: an audited assumption, as no claim observes the
wiped memory.

`Signer` requires `Random`, and the extraction hides `Random` and `transcript::Hasher`
(`--hide-traits`).

## What is not proved

| Gap | Why |
| --- | --- |
| Which transcript a signature covers in the standalone public claims. | `Sig` names only its signer, and the transcript is an external. `dial_accepts_only` therefore says less than an authentication claim over `rules.rs`: not that the listener's signature covers a transcript that extends the dialer's. The claims about runs in [`SAKE model`](README.md) state it over terms, and the four `*_matches_rules` refinement claims connect `protocol.rs` to `rules.rs`. |
| BLAKE3 transcript internals (`commonware_cryptography::transcript::_::new`, `commonware_cryptography::transcript::_::fork`, `commonware_cryptography::transcript::_::append`, `commonware_cryptography::transcript::_::flush`, `commonware_cryptography::transcript::_::summarize`, `commonware_cryptography::transcript::_::as_ref`, `commonware_cryptography::transcript::_::eq`). | Abstracted as externals in `lawful.toml`; assumed only to return deterministically. `Transcript::commit` itself is extracted transparently. |
| X25519 curve arithmetic and `MaybeUninit` internals (`core::mem::maybe_uninit::_::new`, `core::mem::maybe_uninit::_::assume_init_ref`, `x25519_dalek::x25519::_::from`, `commonware_cryptography::x25519::_::clone`, `commonware_cryptography::x25519::_::decapsulate`). | Abstracted as externals in `lawful.toml`; assumed only to return deterministically. `Secret::new` and `Secret::expose` are extracted transparently. |
| Protocol version metadata and codec encoding (`commonware_cryptography::handshake::sake::protocol::_::namespace`, `commonware_cryptography::handshake::sake::protocol::_::from`, `commonware_codec::codec::Encode::encode`, `commonware_codec::mode::_::new`). | Abstracted as externals in `lawful.toml`; assumed only to return deterministically. |
| Non-X25519 KEMs (such as ML-KEM) and non-BLAKE3 transcript hashers (such as SHA-256). | The public claims instantiate `protocol.rs` with `X25519` and `Blake3`, and the single-hash version-separation claims over `rules.rs` assume both versions share one transcript hash function. |
| That dropping a secret wipes its memory. | Assumed to have no other effect (`-assume-pure-drop` in `lawful.toml`). |
| Identity signature schemes and time. | `Participant` stands for the signer, and timestamps are input numbers. |
