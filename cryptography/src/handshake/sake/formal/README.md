# SAKE handshake, proved in Lean

The [model](environment/rules.rs) specifies what each peer commits, signs and checks
in `dial_start`, `listen_start`, `dial_end` and `listen_end`. The claims here run these
steps against a Dolev-Yao attacker. [Seven public-step claims](PUBLIC.md) run
[production](../protocol.rs) directly. Four of them compare the model with production
on the same inputs. See the [shared guide](../../../../../formal/README.md) for the method.

## What an auditor reads

Everything added to verify the handshake lives in one module beside the steps,
[`sake/formal.rs`](../formal.rs), compiled only for tests, the
fuzz target and `cfg(lawful)`. The claims run
[`rules.rs`](environment/rules.rs), the model, which has no imports; cargo lawful
extracts it from `commonware-cryptography` itself. The files follow the layout of [`formal/README.md`](../../../../../formal/README.md).

- [`formal/claims.rs`](claims.rs): the claims. Each takes the hash, if it runs on one, and
  its input. An auditor reads all of it, with:
  - [`claims/inputs.rs`](claims/inputs.rs), one struct per claim holding what it quantifies
    over besides the hash. Claims with the same inputs share one (`Handshake`, `AtTime`,
    `Secrecy`), and `ListenStep`, `DialerRun` and `ListenerRun` are parts that several share.
  - [`claims/terms.rs`](claims/terms.rs), what the claims are stated in: which earlier event
    a claim asks for, what a transcript extends, what a signature was made with.
- [`formal/claims/attacker.rs`](claims/attacker.rs): what the attacker controls, which bounds what the
  claims about runs quantify over, so an auditor reads all of it. `Recipe` and `derive`: a
  Dolev-Yao attacker. It knows a list of terms, and `derive` computes a term from it by a recipe:
  it reads every known term and every public value, builds terms with every constructor whose
  inputs it knows, and opens signatures, which is the only way it takes a term apart. It knows
  every point of small order and re-encodes any key it knows, within its class. A table at the top
  of the file lists the rules. `Action` and `Schedule`: a run executes a list of actions, all
  chosen by the attacker: who dials or answers whom, in which namespace and version, every clock
  value and window, every message a step reads, which it builds from what it knows (`SynRecipe`,
  `SynAckRecipe`), and when an identity key or what a peer keeps leaks. There is no network
  beside the attacker's knowledge: it knows every field of every message sent, so it can rebuild
  and replay any of them. The test-only `Unbound` and `man_in_the_middle` are
  an attack on a deliberately insecure instance (see
  [Why the keys are signed](#why-the-keys-are-signed)).
- [`formal/environment/`](environment): what the claims run on.
  - [`model/`](environment/model), the assumptions the claims rest on, so an auditor reads
    all of it:
    - [`symbolic.rs`](environment/model/symbolic.rs), the cryptographic assumptions. `Term`:
      a value is the term of how it was computed, and two values are equal only when they were
      computed the same way. A transcript is the chain of packets committed to it, a signature
      verifies only for the key and message it was made with, a confirmation is a code of a label
      under a transcript, and a Diffie-Hellman secret is the pair of the two fresh values, smaller
      first, so both peers compute the same term. An ephemeral key is its bytes:
      `Ephemeral(n, raw)` is the key of fresh value `n` in encoding `raw`, and `LowOrder(raw)` a
      point of small order. `class` names the point that X25519, which ignores the top bit, reduces
      modulo the prime and clears the cofactor, reads a key as: every
      encoding of `n` is one class, and every point of small order another. `shared` reads its
      peer only through its class, and gives no secret for a point of small order, as production's
      exchange rejects it; a transcript commits the key's bytes.
    - [`instance.rs`](environment/model/instance.rs), the honest peers' side: `Native`, the
      instance of the model's traits on terms that the steps run on, and the `Signer` of a
      participant; and, with the hash opened, the confirmations `Hashed` and the peer identity
      `Keyed`, which compare transcripts and confirmations only by the bytes of their digests under any
      `Hash<Term>` of the shared hash model,
      [`cryptography/src/formal/environment.rs`](../../../formal/environment.rs). A
      signature verifies when the digest of what it signs has the bytes of the digest of the
      transcript it is checked against, and a confirmation is the digest of a code. The claims
      about single steps run on it, so they do not assume that the hash has no collisions.
    - [`trace.rs`](environment/model/trace.rs), runs of the steps on `Native` against the
      attacker. The claims about runs are stated over what a run records, its `Trace`:
      - A run records what the attacker knows (every field of every message sent and every value
        that leaked, in order), the events in order (a position is a time) and the sessions.
      - A peer's last step takes its session, as production's `dial_end` and `listen_end` take
        `DialState` and `ListenState` by value, so a session finishes at most once and a
        compromise after that finds nothing.
    - [`public.rs`](environment/model/public.rs), the
      signer, keys, signatures and random number generators that the claims of
      [`SAKE public steps`](PUBLIC.md) run production's public steps with.
  - [`harness.rs`](environment/harness.rs), plumbing that packages single steps on the
    hashed instance (the signature a dialer or listener makes, whether a listener rejects a `Syn`,
    the transcript a step checks a signature against) for the claims to compare. It adds no
    assumption.
  - [`extract.rs`](environment/extract.rs), the searches for the collisions the claims
    report. They need no review.
- [`formal/fuzz.rs`](fuzz.rs): the glue that the `sake_formal` fuzz target drives, reviewed
  as a test. `Claim` has one variant per input struct and `check` runs its claims on a hash; the
  hashes are `Rendered` (no collisions), `Constant` (every two terms collide) and
  `Blake3Rendered` (production's BLAKE3). `honest` builds every claim's input from an honest
  handshake, and `run_production` and `run_symbolic` compare production's public steps with the
  hashed instance (see [Production's public steps](#productions-public-steps)).
- [`formal/tests.rs`](tests.rs): the tests, which run every claim on small runs and on honest
  inputs, and compare production's public steps with the hashed instance.

## What is proved

Every claim in this table runs the model's steps, not production's. The refinement claims
`dial_start_matches_rules`, `listen_start_matches_rules`, `dial_end_matches_rules` and
`listen_end_matches_rules` of [`SAKE public steps`](PUBLIC.md) prove that production's steps do what
the model's do on production's transcript and key exchange. The claims below run the same steps on
symbolic or hashed ones: what they assume of these is under
[What is not proved](#what-is-not-proved). The claims that call production are in
[`SAKE public steps`](PUBLIC.md).

| Property | Claims | Kind |
| --- | --- | --- |
| Honest runs complete: when each timestamp is inside the other's window, the four steps accept and both peers return the same secret transcript, in V0 and V1, from any transcript that both start from | `handshake_completes` | Safety and liveness |
| A dialer's signature fixes the namespace, the version, its timestamp, both identities and its ephemeral key; a listener's fixes those and its own timestamp and key; no transcript is signed in both roles. Two signatures that a verifier cannot tell apart and that differ in any of these yield a collision | `dialer_signature_binds`, `listener_signature_binds`, `roles_sign_different_transcripts` | Safety |
| The claims about runs are not empty: the run in which a dialer dials, the listener answers and both finish ends with both finished with one transcript | `handshake_reachable` | Liveness (reachability witness) |
| Dialer authentication: a dialer that finishes with a listener and a secret transcript finishes one that this listener answered earlier for this dialer with this transcript, unless the listener's identity key leaked earlier | `dialer_authentication` | Safety |
| Listener authentication: a listener that finishes with a dialer finishes one that this dialer started earlier with this listener, unless the dialer's identity key leaked earlier; a replayed `Syn` satisfies it | `listener_authentication` | Safety |
| Secrecy, with forward secrecy: no recipe computes the secret transcript of a finished dialer (listener) from what the attacker knows, unless the peer's identity key leaked before the finish or what one of the two peers kept for the handshake leaked; identity keys that leak after the finish do not reveal it | `dialer_secrecy`, `listener_secrecy` | Safety |
| Key confirmation for the listener: a listener that finishes finishes one that its dialer finished earlier with the same transcript, unless before that the dialer's identity key or what one of the peers kept leaked; so replaying a `Syn` does not by itself get a listener to finish, and a listener does not finish on its own confirmation sent back | `listener_key_confirmation` | Safety |
| Injective agreement: no two finishes of dialers share a secret transcript, and no two finishes of listeners do, whatever leaked | `injective_agreement` | Safety |
| Erasure: once both peers finished with one transcript, a compromise of anything afterwards does not reveal it | `erasure` | Safety |
| Versions do not mix: a listener of the other version rejects an honest dialer's `Syn`, and a dialer rejects every answer of a listener of the other version, or the transcript signed and the one checked collide | `listener_rejects_other_version`, `dialer_rejects_other_version` | Safety |
| Keys are read by class but signed by bytes: a step that accepts a message has a key that is not of small order, and a listener rejects an honest dialer's `Syn` whose key was replaced by any other, even an equivalent one with other bytes, or the transcript signed and the one checked collide | `steps_reject_low_order`, `listener_rejects_reencoded_key` | Safety |

## Single steps, runs and the hash

The claims about single steps, every claim whose first argument is a `Hash`, hold for every
`Hash` whose functions return, as the Merkle claims hold for every `Nodes`: they assume nothing of
the hash, not even that it has no collisions. Where a hash with collisions could make a
step accept what the claim rules out, the claim instead exhibits a collision, two different terms
whose digests have the same bytes, and checks it with the shared hash model's `is_collision`. The
searches in `environment/extract.rs` that find the two terms need no review: a claim returns `true` on a collision
only if `is_collision` accepts it. `handshake_completes` needs
no collision: a hash is a function, so equal transcripts have equal digests.

The claims about signatures and versions (`dialer_signature_binds`,
`listener_signature_binds`, `roles_sign_different_transcripts`,
`listener_rejects_other_version`, `dialer_rejects_other_version` and
`listener_rejects_reencoded_key`) also take the key exchange,
an `Exchange`, from their caller and hold for every one whose functions return: none of their
conclusions depends on the secret it computes, and the binding claims compare the ephemeral keys
that the steps send, not the secrets they drew. `handshake_completes`, `steps_reject_low_order`
and the claims about runs keep the symbolic exchange of `Native`: they are about agreement,
secrecy or keys of small order.

The claims about runs, `handshake_reachable` and every claim over a `Schedule` of `Action`s, are stated
on `Native`, whose terms are equal only when they were computed the same way: for them the hash is
still ideal. They hold for every list of actions, so for every attacker strategy. They exclude
lists of more than `usize::MAX / 3` actions, which cannot exist in memory: each action teaches the
attacker at most three terms, and the run's lists must stay representable.

In the Lean, `Run.lean` equates the extracted runs with a fold over lists, `Steps.lean` and
`Hashed.lean` state what each step of the model computes on the symbolic and the hashed instance,
`Kex.lean` what it computes under any key exchange,
and the run invariants live in `Invariant.lean` (every identity key the attacker knows leaked,
and every signature under one was made by its owner's honest step), `Secrecy.lean` and
`Confirmation.lean`.

## Why the keys are signed

The test `unbound_keys_admit_man_in_the_middle` in
[`formal/tests.rs`](tests.rs) is not a claim and is not
extracted: it is a concrete run on `Unbound`, a deliberately insecure instance of the traits whose
transcripts do not commit ephemeral keys, and says nothing about production. It shows Dolev and
Yao's lesson about a public-key protocol that encrypts a message and its sender's name separately,
so that an attacker recombines them: here each ephemeral key travels beside the transcript its
owner signs, not inside it. `man_in_the_middle` in
[`formal/claims/attacker.rs`](claims/attacker.rs), compiled only for
tests, is the attack, using only what the
attacker draws and reads off the wire and the rules of `derive`:

1. It forwards the dialer's `Syn` with its own ephemeral key in place of the dialer's. The
   dialer's signature still verifies, since it does not cover the key, and the listener answers.
2. It forwards the listener's `SynAck` with a second key of its own in place of the listener's,
   and with a confirmation of the transcript the dialer will compute: the dialer's signed
   transcript, which a signature reveals, the listener's timestamp, and the secret of the
   dialer's public key with the attacker's second key.
3. It sends the listener a confirmation of the listener's transcript, computed the same way.

Both peers finish, each with a secret transcript the attacker computes, and the two differ, so
neither shares a key with the other. The test also runs the same attack on the symbolic instance of
the model's steps, where the dialer rejects the forged `SynAck`: the listener's signature covers
both keys. `dialer_authentication` and `dialer_secrecy` prove that no attack succeeds there.

## Production's public steps

The [refinement claims](PUBLIC.md) connect each model step to its public counterpart. `run_production` and
`run_symbolic` in [`formal/fuzz.rs`](fuzz.rs) run
production's public steps (BLAKE3, X25519 and Ed25519) and the hashed instance on one scenario.
The test `production_and_model_agree` runs them on every combination of a set of namespaces,
versions, expected peers and timestamps, and the `sake_formal` fuzz target on arbitrary scenarios,
and both check that the two accept and reject the same messages for the same reason. This is a
test, not a proof.

## Why these claims do not call the public functions

The public signatures fix the cryptography. `Context`, `DialState` and `ListenState` hold a
BLAKE3 `Transcript`, `Syn` and `SynAck` an X25519 `EphemeralPublicKey`, and the steps commit
through the trait implementations of `Scheme`. Only the signer, the peer's key and the random
number generator are generic. Through the public functions, so in
[`SAKE public steps`](PUBLIC.md), BLAKE3 and X25519 are external functions
of which a claim assumes only that they return. That suffices for what a step accepts and when it
draws, which `listen_draws_after_verifying`, `listen_accepts_only` and `dial_accepts_only` state
there. It does not suffice here:

- The claims about binding, versions and re-encoded keys conclude that two transcripts differ or
  collide, and `handshake_completes` that both peers compute one transcript: they need
  transcripts that are terms, or a hash that the claim can call.
- `steps_reject_low_order` and `handshake_completes` need what X25519 computes.
- The claims about runs compose the steps over symbolic terms, against an attacker that derives
  terms. The public signatures offer no way to substitute terms for BLAKE3 and X25519 values.

These claims therefore run the steps of `rules.rs`, which the refinement claims instantiate with
`Scheme` (see [Production's public steps](#productions-public-steps)).

## What is not proved

| Gap | Why |
| --- | --- |
| The public functions `dial_start`, `listen_start`, `dial_end` and `listen_end` in the claims of this target. | See [Why these claims do not call the public functions](#why-these-claims-do-not-call-the-public-functions). That they do what the steps of `rules.rs` do, their glue included (the version's flag, the window and the errors), is proved by the refinement claims of [`SAKE public steps`](PUBLIC.md), and tested by `production_and_model_agree` and the `sake_formal` fuzz target. |
| The production instance: BLAKE3 transcripts and their framing, X25519, the identity signatures, zeroization. | The claims hold for the symbolic and hashed instances; their terms are the assumptions. The hashed instance assumes nothing of the hash, but its digests are of terms, not of BLAKE3's framing of their bytes. |
| Hash collisions in runs. | The claims about runs run on `Native`, whose transcripts are equal only when they were committed the same way. |
| X25519's classes as curve points. | The model names a class by a fresh value or by small order, not by a point. The test `x25519_reads_equivalent_keys_as_one_point` checks with x25519-dalek that a set top bit and an unreduced coordinate keep the secret and that the point 0 gives the all-zero one, and `production_and_model_reject_reencoded_key` that production and the model reject a re-encoded key alike. |
| Time. Timestamps are attacker-chosen numbers; the window appears only in `handshake_completes`, `handshake_reachable` and the claims of `SAKE public steps`. | The clock is outside the steps. |
| The codecs, the stream wrapper and the record protocol. | Outside `rules.rs`. |
