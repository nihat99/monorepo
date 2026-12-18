import LawfulCheck.Check
import LawfulCheck.Result
import CommonwareCryptography.Gen.Funs

/-! # The claims about production's public steps

Proves `listen_draws_after_verifying`, `listen_accepts_only` and `dial_accepts_only` of
`cryptography/src/handshake/sake/formal/claims.rs`, which run production's public `listen_start`,
`dial_start` and `dial_end` of `cryptography/src/handshake/sake/protocol.rs`. Each proof takes
the result of every external function from the hypothesis that it returns, unfolds the steps, and
splits on the window, the signer and the result of the key exchange. Checked; nothing here is
trusted. Like `Check.lean`, which it imports, this file is not a module. -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace sake_public
open Aeneas Aeneas.Std
open commonware_cryptography
open handshake.sake.formal.environment.model.public handshake.sake.protocol handshake.sake.rules

/-- The element of an array of one, as `Slice.index_usize` reads it. -/
def byte0 {α : Type} [Inhabited α] (a : Std.Array α 1#usize) : α := a.val.getD 0 default

@[simp] theorem idx0 {α : Type} [Inhabited α] (a : Std.Array α 1#usize) :
    Slice.index_usize (Array.to_slice a) 0#usize = Result.ok (byte0 a) := by
  have hp := a.property
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, byte0]
  rcases hv : a.val with _ | ⟨x, l⟩
  · simp [hv] at hp
  · simp [Array.to_slice, hv]

@[simp] theorem byte0_make {α : Type} [Inhabited α] (x : α) (h) :
    byte0 (Array.make 1#usize [x] h) = x := by
  simp [byte0]

@[simp] theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

/-- A commit that returns, as a pair, so that the steps' matches on it reduce. -/
theorem commit_pair {ext : Externals}
    (h : ∀ a b, ∃ v, ext.transcript_Transcript_commit a b = Result.ok v) :
    ∀ a b, ∃ t c, ext.transcript_Transcript_commit a b = Result.ok (t, c) := fun a b => by
  obtain ⟨⟨t, c⟩, h⟩ := h a b; exact ⟨t, c, h⟩

/-- A key exchange that returns, as a pair. -/
theorem exchange_pair {ext : Externals}
    (h : ∀ a b c d, ∃ v,
      ext.handshake_sake_protocol_ExchangeSchemeTranscriptEphemeralPublicKeySecretKey_exchange a b c d
        = Result.ok v) :
    ∀ a b c d, ∃ x t,
      ext.handshake_sake_protocol_ExchangeSchemeTranscriptEphemeralPublicKeySecretKey_exchange a b c d
        = Result.ok (x, t) := fun a b c d => by
  obtain ⟨⟨x, t⟩, h⟩ := h a b c d; exact ⟨x, t, h⟩

theorem listen_accepts_only_true : claim% commonware_cryptography.handshake.sake.formal.claims.listen_accepts_only := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  choose f0 hf0 using h0
  choose f2 hf2 using h2
  choose f3 hf3 using h3
  choose f4 hf4 using h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 c7 hf7 using commit_pair h7
  choose f8 g8 hf8 using exchange_pair h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using h11
  choose f12 hf12 using h12
  choose f13 hf13 using h13
  choose f14 hf14 using h14
  simp [handshake.sake.formal.claims.listen_accepts_only, handshake.sake.formal.environment.harness.public_context,
    handshake.sake.protocol.Context.new,
    Version.transcript, Version.binds_identity_before_syn, Window.new, Window.contains,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesTermsTranscriptEphemeralPublicKey.time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesTermsTranscriptEphemeralPublicKey.ephemeral,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesExchangeTranscriptEphemeralPublicKeySecretKey.public,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesConfirmTranscriptSummary.confirmation,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesConfirmTranscriptSummary.same,
    IdentitySTranscriptClause0_Signature.Blanket.commit, IdentitySTranscriptClause0_Signature.Blanket.sign,
    PeerPTranscriptClause0_Clause0_Signature.Blanket.commit,
    PeerPTranscriptClause0_Clause0_Signature.Blanket.verify,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey, Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig, Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant, FreshRSecretKey.Blanket.draw, handshake.sake.exchange.SecretKey.new,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Rejection.error,
    handshake.sake.formal.claims.terms.within, handshake.sake.formal.claims.terms.signs_as,
    handshake.sake.formal.environment.harness.syn, handshake.sake.protocol.listen_start,
    handshake.sake.rules.listen_start, listen_start.closure.Insts.CoreOpsFunctionFnOnceTupleRejectionError,
    listen_start.closure.Insts.CoreOpsFunctionFnOnceTupleRejectionError.call_once,
    hf0, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote⟩, ⟨time, epk, sig⟩⟩ := input
  cases version <;> rcases hm : f5 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    split_ifs <;> simp [hs, ht, hb]

theorem listen_draws_after_verifying_true : claim% commonware_cryptography.handshake.sake.formal.claims.listen_draws_after_verifying := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  choose f0 hf0 using h0
  choose f2 hf2 using h2
  choose f3 hf3 using h3
  choose f4 hf4 using h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 c7 hf7 using commit_pair h7
  choose f8 g8 hf8 using exchange_pair h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using h11
  choose f12 hf12 using h12
  choose f13 hf13 using h13
  choose f14 hf14 using h14
  simp [handshake.sake.formal.claims.listen_draws_after_verifying, handshake.sake.formal.environment.harness.public_context,
    handshake.sake.protocol.Context.new,
    Version.transcript, Version.binds_identity_before_syn, Window.new, Window.contains,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesTermsTranscriptEphemeralPublicKey.time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesTermsTranscriptEphemeralPublicKey.ephemeral,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesExchangeTranscriptEphemeralPublicKeySecretKey.public,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesConfirmTranscriptSummary.confirmation,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesConfirmTranscriptSummary.same,
    IdentitySTranscriptClause0_Signature.Blanket.commit, IdentitySTranscriptClause0_Signature.Blanket.sign,
    PeerPTranscriptClause0_Clause0_Signature.Blanket.commit,
    PeerPTranscriptClause0_Clause0_Signature.Blanket.verify,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey, Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig, Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant, FreshRSecretKey.Blanket.draw, handshake.sake.exchange.SecretKey.new,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Rejection.error,
    handshake.sake.formal.claims.terms.within, handshake.sake.formal.claims.terms.signs_as,
    handshake.sake.formal.environment.harness.syn, handshake.sake.protocol.listen_start,
    handshake.sake.rules.listen_start, listen_start.closure.Insts.CoreOpsFunctionFnOnceTupleRejectionError,
    listen_start.closure.Insts.CoreOpsFunctionFnOnceTupleRejectionError.call_once, Refuses.Insts.Rand_coreTryCryptoRngNever, Refuses.Insts.Rand_coreTryRngNever, Refuses.Insts.Rand_coreTryRngNever.try_fill_bytes, handshake.sake.formal.environment.harness.rejects_syn, handshake.sake.formal.environment.harness.rejected_alike,
    hf0, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote⟩, ⟨time, epk, sig⟩⟩ := input
  cases version <;> rcases hm : f5 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    split_ifs <;> simp [hs, ht, hb]

theorem dial_accepts_only_true : claim% commonware_cryptography.handshake.sake.formal.claims.dial_accepts_only := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  choose f0 hf0 using h0
  choose f2 hf2 using h2
  choose f3 hf3 using h3
  choose f4 hf4 using h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 c7 hf7 using commit_pair h7
  choose f8 g8 hf8 using exchange_pair h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using h11
  choose f12 hf12 using h12
  choose f13 hf13 using h13
  choose f14 hf14 using h14
  simp [handshake.sake.formal.claims.dial_accepts_only, handshake.sake.formal.environment.harness.public_context,
    handshake.sake.protocol.Context.new,
    Version.transcript, Version.binds_identity_before_syn, Window.new, Window.contains,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesTermsTranscriptEphemeralPublicKey.time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesTermsTranscriptEphemeralPublicKey.ephemeral,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesExchangeTranscriptEphemeralPublicKeySecretKey.public,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesConfirmTranscriptSummary.confirmation,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeRulesConfirmTranscriptSummary.same,
    IdentitySTranscriptClause0_Signature.Blanket.commit, IdentitySTranscriptClause0_Signature.Blanket.sign,
    PeerPTranscriptClause0_Clause0_Signature.Blanket.commit,
    PeerPTranscriptClause0_Clause0_Signature.Blanket.verify,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey, Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig, Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant, FreshRSecretKey.Blanket.draw, handshake.sake.exchange.SecretKey.new,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Rejection.error,
    handshake.sake.formal.claims.terms.within, handshake.sake.formal.claims.terms.signs_as,
    handshake.sake.formal.environment.harness.syn_ack, handshake.sake.protocol.dial_start,
    handshake.sake.rules.dial_start, handshake.sake.protocol.dial_end, handshake.sake.rules.dial_end,
    dial_end.closure.Insts.CoreOpsFunctionFnOnceTupleRejectionError,
    dial_end.closure.Insts.CoreOpsFunctionFnOnceTupleRejectionError.call_once,
    hf0, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote⟩, ⟨time, epk, sig, conf⟩⟩ := input
  cases version <;> rcases hm : f5 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    split_ifs <;> simp [hs, ht, hb]

end sake_public
