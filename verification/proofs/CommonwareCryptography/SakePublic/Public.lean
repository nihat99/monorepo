import LawfulCheck.Check
import LawfulCheck.Result
import CommonwareCryptography.Gen.Funs

/-! # The claims about production's public steps

Proves `listen_draws_after_verifying`, `listen_accepts_only`, `dial_accepts_only`, and the four
refinement claims (`dial_start_matches_rules`, `listen_start_matches_rules`,
`dial_end_matches_rules`, `listen_end_matches_rules`) of
`cryptography/src/handshake/sake/formal/claims.rs`, which run production's public `dial_start`,
`listen_start`, `dial_end`, and `listen_end` of `cryptography/src/handshake/sake/protocol.rs`.
Each proof takes the result of every external function from the hypothesis that it returns,
unfolds the steps, and splits on the window, the signer, the key exchange, and the confirmation
check. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module. -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace sake_public
open Aeneas Aeneas.Std
open commonware_cryptography
open handshake.sake.formal.environment.model.public handshake.sake.protocol
open handshake.sake.formal.environment.rules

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

@[simp] theorem array_index_range_full {α : Type} {n : Std.Usize} (a : Std.Array α n) :
    core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice α)) a () =
    Result.ok a.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]

@[simp] theorem range_contains_u64 (s e x : Std.U64) :
    core.ops.range.Range.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 { start := s, «end» := e } x =
    Result.ok (decide (s.val ≤ x.val) && decide (x.val < e.val)) := by
  simp [core.ops.range.Range.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.RangeBoundsRange, core.ops.range.RangeBoundsRange.start_bound,
    core.ops.range.RangeBoundsRange.end_bound, core.cmp.PartialOrdU64,
    core.cmp.impls.PartialOrdU64.le, core.cmp.impls.PartialOrdU64.lt]
  by_cases hs : s.val ≤ x.val <;> by_cases ht : x.val < e.val <;> simp [hs, ht]

@[simp] theorem label_l2d_eq :
    handshake.sake.protocol.LABEL_CONFIRMATION_L2D =
    handshake.sake.formal.environment.rules.LABEL_CONFIRMATION_L2D := by
  unfold handshake.sake.protocol.LABEL_CONFIRMATION_L2D
    handshake.sake.formal.environment.rules.LABEL_CONFIRMATION_L2D
  rfl

@[simp] theorem label_d2l_eq :
    handshake.sake.protocol.LABEL_CONFIRMATION_D2L =
    handshake.sake.formal.environment.rules.LABEL_CONFIRMATION_D2L := by
  unfold handshake.sake.protocol.LABEL_CONFIRMATION_D2L
    handshake.sake.formal.environment.rules.LABEL_CONFIRMATION_D2L
  rfl

/-- An append that returns, as a pair, so that Transcript.commit reduces. -/
theorem append_pair {ext : Externals}
    (h : ∀ {H T1 : Type} (inst : bytes.buf.buf_impl.Buf T1)
      (a : transcript.Transcript H) (b : T1),
      ∃ v, ext.transcript_Transcript_append inst a b = Result.ok v) :
    ∀ {H T1 : Type} (inst : bytes.buf.buf_impl.Buf T1)
      (a : transcript.Transcript H) (b : T1),
      ∃ t c, ext.transcript_Transcript_append inst a b = Result.ok (t, c) := fun inst a b => by
  obtain ⟨⟨t, c⟩, h⟩ := h inst a b; exact ⟨t, c, h⟩

@[simp] theorem same_summary_refl {ext : Externals}
    (f : transcript.Summary → transcript.Summary → Bool)
    (hf : ∀ a b, ext.transcript_PartialEqSummarySummary_eq a b = Result.ok (f a b))
    (s : transcript.Summary) :
    handshake.sake.formal.environment.harness.same_summary ext s s = Result.ok true := by
  simp [handshake.sake.formal.environment.harness.same_summary, hf]

theorem listen_accepts_only_true : claim% commonware_cryptography.handshake.sake.formal.claims.listen_accepts_only := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  choose f0 hf0 using h0
  choose f1 hf1 using h1
  choose f2 hf2 using @h2
  choose f3 hf3 using @h3
  choose f4 hf4 using @h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 hf7 using h7
  choose f8 hf8 using h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using @h11
  choose f12 c12 hf12 using @append_pair ext @h12
  choose f13 hf13 using @h13
  choose f14 hf14 using @h14
  choose f15 hf15 using h15
  choose f16 hf16 using h16
  choose f17 hf17 using h17
  simp [handshake.sake.formal.claims.listen_accepts_only,
    handshake.sake.formal.environment.harness.public_context,
    handshake.sake.formal.environment.harness.names,
    handshake.sake.protocol.Names.new,
    handshake.sake.protocol.Context.new,
    core.option.Option.map_or_else,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript.call_once,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript.call_once,
    transcript.Transcript.commit,
    handshake.sake.protocol.Context.into_parts,
    handshake.sake.protocol.Version.early,
    handshake.sake.protocol.Version.commit_names_for_formal,
    handshake.sake.protocol.Syn.new,
    handshake.sake.protocol.Syn.into_parts,
    handshake.sake.protocol.SynAck.new,
    handshake.sake.protocol.SynAck.into_parts,
    handshake.sake.protocol.Ack.new,
    handshake.sake.protocol.Ack.impl.confirmation,
    handshake.sake.protocol.DialState.impl.dk,
    handshake.sake.protocol.DialState.impl.peer_identity,
    handshake.sake.protocol.DialState.impl.transcript,
    handshake.sake.protocol.DialState.impl.ok_timestamps,
    handshake.sake.protocol.ListenState.new,
    handshake.sake.protocol.ListenState.impl.transcript,
    Version.transcript, Version.binds_identity_before_syn,
    Version.commit_names, Version.syn_summary,
    handshake.signed.start_transcript, handshake.signed.commit_syn, handshake.signed.commit_syn_ack,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey, Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig, Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate,
    secret.Secret.new, secret.Secret.expose, x25519.SecretKey.public,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.encapsulate,
    x25519.EphemeralPublicKey.Insts.CoreCloneClone,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    handshake.sake.formal.claims.terms.within, handshake.sake.formal.claims.terms.signs_as,
    handshake.sake.formal.environment.harness.syn, handshake.sake.protocol.listen_start,
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hf15, hf16, hf17, hf17]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote, local_name, peer_name⟩, ⟨time, epk, sig⟩⟩ := input
  cases version <;> rcases hm : f8 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index] <;>
    (try cases f0 _ _) <;> simp [hs, ht, hb] <;> (try split_ifs) <;> simp [hs, ht, hb]

theorem listen_draws_after_verifying_true : claim% commonware_cryptography.handshake.sake.formal.claims.listen_draws_after_verifying := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  choose f0 hf0 using h0
  choose f1 hf1 using h1
  choose f2 hf2 using @h2
  choose f3 hf3 using @h3
  choose f4 hf4 using @h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 hf7 using h7
  choose f8 hf8 using h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using @h11
  choose f12 c12 hf12 using @append_pair ext @h12
  choose f13 hf13 using @h13
  choose f14 hf14 using @h14
  choose f15 hf15 using h15
  choose f16 hf16 using h16
  choose f17 hf17 using h17
  simp [handshake.sake.formal.claims.listen_draws_after_verifying,
    handshake.sake.formal.environment.harness.public_context,
    handshake.sake.formal.environment.harness.names,
    handshake.sake.protocol.Names.new,
    handshake.sake.protocol.Context.new,
    core.option.Option.map_or_else,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript.call_once,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript.call_once,
    transcript.Transcript.commit,
    handshake.sake.protocol.Context.into_parts,
    handshake.sake.protocol.Version.early,
    handshake.sake.protocol.Version.commit_names_for_formal,
    handshake.sake.protocol.Syn.new,
    handshake.sake.protocol.Syn.into_parts,
    handshake.sake.protocol.SynAck.new,
    handshake.sake.protocol.SynAck.into_parts,
    handshake.sake.protocol.Ack.new,
    handshake.sake.protocol.Ack.impl.confirmation,
    handshake.sake.protocol.DialState.impl.dk,
    handshake.sake.protocol.DialState.impl.peer_identity,
    handshake.sake.protocol.DialState.impl.transcript,
    handshake.sake.protocol.DialState.impl.ok_timestamps,
    handshake.sake.protocol.ListenState.new,
    handshake.sake.protocol.ListenState.impl.transcript,
    Version.transcript, Version.binds_identity_before_syn,
    Version.commit_names, Version.syn_summary,
    handshake.signed.start_transcript, handshake.signed.commit_syn, handshake.signed.commit_syn_ack,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey, Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig, Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate,
    secret.Secret.new, secret.Secret.expose, x25519.SecretKey.public,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.encapsulate,
    x25519.EphemeralPublicKey.Insts.CoreCloneClone,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    Refuses.Insts.Rand_coreTryCryptoRngNever, Refuses.Insts.Rand_coreTryRngNever,
    Refuses.Insts.Rand_coreTryRngNever.try_fill_bytes,
    handshake.sake.formal.environment.harness.rejects_syn,
    handshake.sake.formal.environment.harness.rejected_alike,
    handshake.sake.formal.environment.harness.syn, handshake.sake.protocol.listen_start,
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hf15, hf16, hf17, hf17]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote, local_name, peer_name⟩, ⟨time, epk, sig⟩⟩ := input
  cases version <;> rcases hm : f8 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index] <;>
    (try cases f0 _ _) <;> simp [hs, ht, hb] <;> (try split_ifs) <;> simp [hs, ht, hb]

theorem dial_accepts_only_true : claim% commonware_cryptography.handshake.sake.formal.claims.dial_accepts_only := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  choose f0 hf0 using h0
  choose f1 hf1 using h1
  choose f2 hf2 using @h2
  choose f3 hf3 using @h3
  choose f4 hf4 using @h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 hf7 using h7
  choose f8 hf8 using h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using @h11
  choose f12 c12 hf12 using @append_pair ext @h12
  choose f13 hf13 using @h13
  choose f14 hf14 using @h14
  choose f15 hf15 using h15
  choose f16 hf16 using h16
  choose f17 hf17 using h17
  simp [handshake.sake.formal.claims.dial_accepts_only,
    handshake.sake.formal.environment.harness.public_context,
    handshake.sake.formal.environment.harness.names,
    handshake.sake.protocol.Names.new,
    handshake.sake.protocol.Context.new,
    core.option.Option.map_or_else,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript.call_once,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript.call_once,
    transcript.Transcript.commit,
    handshake.sake.protocol.Context.into_parts,
    handshake.sake.protocol.Version.early,
    handshake.sake.protocol.Version.commit_names_for_formal,
    handshake.sake.protocol.Syn.new,
    handshake.sake.protocol.Syn.into_parts,
    handshake.sake.protocol.SynAck.new,
    handshake.sake.protocol.SynAck.into_parts,
    handshake.sake.protocol.Ack.new,
    handshake.sake.protocol.Ack.impl.confirmation,
    handshake.sake.protocol.DialState.impl.dk,
    handshake.sake.protocol.DialState.impl.peer_identity,
    handshake.sake.protocol.DialState.impl.transcript,
    handshake.sake.protocol.DialState.impl.ok_timestamps,
    handshake.sake.protocol.ListenState.new,
    handshake.sake.protocol.ListenState.impl.transcript,
    Version.transcript, Version.binds_identity_before_syn,
    Version.commit_names, Version.syn_summary,
    handshake.signed.start_transcript, handshake.signed.commit_syn, handshake.signed.commit_syn_ack,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey, Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig, Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate,
    secret.Secret.new, secret.Secret.expose, x25519.SecretKey.public,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.encapsulate,
    x25519.EphemeralPublicKey.Insts.CoreCloneClone,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    transcript.Summary.Insts.CoreCmpPartialEqSummary,
    handshake.sake.formal.claims.terms.within, handshake.sake.formal.claims.terms.signs_as,
    handshake.sake.formal.environment.harness.syn_ack, handshake.sake.protocol.dial_start,
    handshake.sake.protocol.dial_end,
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hf15, hf16, hf17, hf17]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote, local_name, peer_name⟩, ⟨time, epk, sig, conf⟩⟩ := input
  cases version <;> rcases hm : f8 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index] <;>
    (try cases f0 _ _) <;> simp [hs, ht, hb] <;> (try split_ifs) <;> simp [hs, ht, hb]

theorem dial_start_matches_rules_true : claim% commonware_cryptography.handshake.sake.formal.claims.dial_start_matches_rules := by
  intro ext peer h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  choose f0 hf0 using h0
  choose f1 hf1 using h1
  choose f2 hf2 using @h2
  choose f3 hf3 using @h3
  choose f4 hf4 using @h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 hf7 using h7
  choose f8 hf8 using h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using @h11
  choose f12 c12 hf12 using @append_pair ext @h12
  choose f13 hf13 using @h13
  choose f14 hf14 using @h14
  choose f15 hf15 using h15
  choose f16 hf16 using h16
  choose f17 hf17 using h17
  simp [handshake.sake.formal.claims.dial_start_matches_rules,
    handshake.sake.formal.environment.harness.public_context,
    handshake.sake.formal.environment.harness.names,
    handshake.sake.protocol.Names.new,
    handshake.sake.formal.environment.harness.same_epk,
    handshake.sake.formal.environment.harness.same_transcript,
    handshake.sake.protocol.Context.new,
    core.option.Option.map_or_else,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript.call_once,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript.call_once,
    transcript.Transcript.commit,
    handshake.sake.protocol.Context.into_parts,
    handshake.sake.protocol.Version.early,
    handshake.sake.protocol.Version.commit_names_for_formal,
    handshake.sake.protocol.Syn.new,
    handshake.sake.protocol.Syn.into_parts,
    handshake.sake.protocol.SynAck.new,
    handshake.sake.protocol.SynAck.into_parts,
    handshake.sake.protocol.Ack.new,
    handshake.sake.protocol.Ack.impl.confirmation,
    handshake.sake.protocol.DialState.impl.dk,
    handshake.sake.protocol.DialState.impl.peer_identity,
    handshake.sake.protocol.DialState.impl.transcript,
    handshake.sake.protocol.DialState.impl.ok_timestamps,
    handshake.sake.protocol.ListenState.new,
    handshake.sake.protocol.ListenState.impl.transcript,
    Version.transcript, Version.binds_identity_before_syn,
    Version.commit_names, Version.syn_summary,
    handshake.signed.start_transcript, handshake.signed.commit_syn, handshake.signed.commit_syn_ack,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.syn_time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.ephemeral,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey.public,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket.commit,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket.sign,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket.commit,
    FreshRSecretKey.Blanket,
    FreshRSecretKey.Blanket.draw,
    transcript.Transcript.sign, transcript.Summary.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey,
    Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    participant,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate,
    secret.Secret.new, secret.Secret.expose, x25519.SecretKey.public,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.encapsulate,
    x25519.EphemeralPublicKey.Insts.CoreCloneClone,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    handshake.sake.protocol.dial_start,
    handshake.sake.formal.environment.rules.dial_start,
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17,
    same_summary_refl f10 hf10]
  obtain ⟨ns, now, start, stop, version, loc, remote, local_name, peer_name⟩ := peer
  cases version <;> rcases hm : f8 _ with _ | modes <;>
    simp [hm, Array.to_slice_mut, same_summary_refl f10 hf10,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]

theorem listen_start_matches_rules_true : claim% commonware_cryptography.handshake.sake.formal.claims.listen_start_matches_rules := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  choose f0 hf0 using h0
  choose f1 hf1 using h1
  choose f2 hf2 using @h2
  choose f3 hf3 using @h3
  choose f4 hf4 using @h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 hf7 using h7
  choose f8 hf8 using h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using @h11
  choose f12 c12 hf12 using @append_pair ext @h12
  choose f13 hf13 using @h13
  choose f14 hf14 using @h14
  choose f15 hf15 using h15
  choose f16 hf16 using h16
  choose f17 hf17 using h17
  simp [handshake.sake.formal.claims.listen_start_matches_rules,
    handshake.sake.formal.environment.harness.public_context,
    handshake.sake.formal.environment.harness.names,
    handshake.sake.protocol.Names.new,
    handshake.sake.formal.environment.harness.syn,
    handshake.sake.formal.environment.harness.rules_syn,
    handshake.sake.formal.environment.harness.same_epk,
    handshake.sake.formal.environment.harness.same_transcript,
    handshake.sake.formal.environment.harness.same_rejection,
    handshake.sake.protocol.Context.new,
    core.option.Option.map_or_else,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript.call_once,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript.call_once,
    transcript.Transcript.commit,
    handshake.sake.protocol.Context.into_parts,
    handshake.sake.protocol.Version.early,
    handshake.sake.protocol.Version.commit_names_for_formal,
    handshake.sake.protocol.Syn.new,
    handshake.sake.protocol.Syn.into_parts,
    handshake.sake.protocol.SynAck.new,
    handshake.sake.protocol.SynAck.into_parts,
    handshake.sake.protocol.Ack.new,
    handshake.sake.protocol.Ack.impl.confirmation,
    handshake.sake.protocol.DialState.impl.dk,
    handshake.sake.protocol.DialState.impl.peer_identity,
    handshake.sake.protocol.DialState.impl.transcript,
    handshake.sake.protocol.DialState.impl.ok_timestamps,
    handshake.sake.protocol.ListenState.new,
    handshake.sake.protocol.ListenState.impl.transcript,
    Version.transcript, Version.binds_identity_before_syn,
    Version.commit_names, Version.syn_summary, Window.contains,
    handshake.signed.start_transcript, handshake.signed.commit_syn, handshake.signed.commit_syn_ack,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.syn_time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.ephemeral,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey.public,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey.exchange,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary.confirmation,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary.same,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket.commit,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket.sign,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket.commit,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket.verify,
    FreshRSecretKey.Blanket,
    FreshRSecretKey.Blanket.draw,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey,
    Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig,
    Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate,
    secret.Secret.new, secret.Secret.expose, x25519.SecretKey.public,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.encapsulate,
    x25519.EphemeralPublicKey.Insts.CoreCloneClone,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    handshake.sake.protocol.listen_start,
    handshake.sake.formal.environment.rules.listen_start,
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17,
    same_summary_refl f10 hf10]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote, local_name, peer_name⟩, ⟨time, epk, sig⟩⟩ := input
  cases version <;> rcases hm : f8 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut, same_summary_refl f10 hf10,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index] <;>
    (try cases f0 _ _) <;> (try simp_all [hs, ht, hb, same_summary_refl f10 hf10]) <;> (try split_ifs) <;> (try simp_all [hs, ht, hb, same_summary_refl f10 hf10])

theorem dial_end_matches_rules_true : claim% commonware_cryptography.handshake.sake.formal.claims.dial_end_matches_rules := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  choose f0 hf0 using h0
  choose f1 hf1 using h1
  choose f2 hf2 using @h2
  choose f3 hf3 using @h3
  choose f4 hf4 using @h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 hf7 using h7
  choose f8 hf8 using h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using @h11
  choose f12 c12 hf12 using @append_pair ext @h12
  choose f13 hf13 using @h13
  choose f14 hf14 using @h14
  choose f15 hf15 using h15
  choose f16 hf16 using h16
  choose f17 hf17 using h17
  simp [handshake.sake.formal.claims.dial_end_matches_rules,
    handshake.sake.formal.environment.harness.public_context,
    handshake.sake.formal.environment.harness.names,
    handshake.sake.protocol.Names.new,
    handshake.sake.formal.environment.harness.syn_ack,
    handshake.sake.formal.environment.harness.rules_syn_ack,
    handshake.sake.formal.environment.harness.same_transcript,
    handshake.sake.formal.environment.harness.same_rejection,
    handshake.sake.protocol.Context.new,
    core.option.Option.map_or_else,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript.call_once,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript.call_once,
    transcript.Transcript.commit,
    handshake.sake.protocol.Context.into_parts,
    handshake.sake.protocol.Version.early,
    handshake.sake.protocol.Version.commit_names_for_formal,
    handshake.sake.protocol.Syn.new,
    handshake.sake.protocol.Syn.into_parts,
    handshake.sake.protocol.SynAck.new,
    handshake.sake.protocol.SynAck.into_parts,
    handshake.sake.protocol.Ack.new,
    handshake.sake.protocol.Ack.impl.confirmation,
    handshake.sake.protocol.DialState.impl.dk,
    handshake.sake.protocol.DialState.impl.peer_identity,
    handshake.sake.protocol.DialState.impl.transcript,
    handshake.sake.protocol.DialState.impl.ok_timestamps,
    handshake.sake.protocol.ListenState.new,
    handshake.sake.protocol.ListenState.impl.transcript,
    Version.transcript, Version.binds_identity_before_syn,
    Version.commit_names, Version.syn_summary, Window.contains,
    handshake.signed.start_transcript, handshake.signed.commit_syn, handshake.signed.commit_syn_ack,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.syn_time,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesTermsTranscriptBlake3EphemeralPublicKey.ephemeral,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey.public,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesExchangeTranscriptBlake3EphemeralPublicKeySecretKey.exchange,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary.confirmation,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary.same,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket.commit,
    IdentitySTranscriptBlake3Clause0_Signature.Blanket.sign,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket.commit,
    PeerPTranscriptBlake3Clause0_Clause0_Signature.Blanket.verify,
    FreshRSecretKey.Blanket,
    FreshRSecretKey.Blanket.draw,
    transcript.Transcript.sign, transcript.Transcript.verify, transcript.Summary.sign,
    transcript.Summary.verify,
    Participant.Insts.Commonware_cryptographySignerSigKey,
    Key.Insts.Commonware_cryptographyPublicKeySig,
    Participant.Insts.Commonware_cryptographySignerSigKey.sign,
    Participant.Insts.Commonware_cryptographySignerSigKey.public_key,
    Key.Insts.Commonware_cryptographyVerifierSig,
    Key.Insts.Commonware_cryptographyVerifierSig.verify,
    participant,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate,
    secret.Secret.new, secret.Secret.expose, x25519.SecretKey.public,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.SecretKey.public.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey,
    x25519.KemX25519SecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.generate.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EphemeralSecretEphemeralPublicKey.call_once,
    x25519.X25519.Insts.Commonware_cryptographyKemSecretKeyEphemeralPublicKeyEphemeralPublicKeyArrayU832.encapsulate,
    x25519.EphemeralPublicKey.Insts.CoreCloneClone,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    x25519_dalek.x25519.EphemeralSecret.random_from_rng,
    rand_core.CryptoRngRNever.Blanket, rand_core.Rng.Blanket, rand_core.Rng.Blanket.fill_bytes,
    Zeros.Insts.Rand_coreTryCryptoRngNever, Zeros.Insts.Rand_coreTryRngNever,
    Zeros.Insts.Rand_coreTryRngNever.try_fill_bytes,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    transcript.Summary.Insts.CoreCmpPartialEqSummary,
    handshake.sake.protocol.dial_start, handshake.sake.protocol.dial_end,
    handshake.sake.formal.environment.rules.dial_start,
    handshake.sake.formal.environment.rules.dial_end,
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17,
    same_summary_refl f10 hf10]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote, local_name, peer_name⟩, ⟨time, epk, sig, conf⟩⟩ := input
  cases version <;> rcases hm : f8 _ with _ | modes <;>
    by_cases hs : start.val ≤ time.val <;> by_cases ht : time.val < stop.val <;>
    by_cases hb : byte0 sig = remote <;>
    simp [hm, hs, ht, hb, Array.to_slice_mut, same_summary_refl f10 hf10,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index] <;>
    (try cases f0 _ _) <;> (try simp_all [hs, ht, hb, same_summary_refl f10 hf10]) <;> (try split_ifs) <;> (try simp_all [hs, ht, hb, same_summary_refl f10 hf10])

theorem listen_end_matches_rules_true : claim% commonware_cryptography.handshake.sake.formal.claims.listen_end_matches_rules := by
  intro ext input h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [← LawfulCheck.exists_ok_iff_spec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  choose f0 hf0 using h0
  choose f1 hf1 using h1
  choose f2 hf2 using @h2
  choose f3 hf3 using @h3
  choose f4 hf4 using @h4
  choose f5 hf5 using h5
  choose f6 hf6 using @h6
  choose f7 hf7 using h7
  choose f8 hf8 using h8
  choose f9 hf9 using h9
  choose f10 hf10 using h10
  choose f11 hf11 using @h11
  choose f12 c12 hf12 using @append_pair ext @h12
  choose f13 hf13 using @h13
  choose f14 hf14 using @h14
  choose f15 hf15 using h15
  choose f16 hf16 using h16
  choose f17 hf17 using h17
  simp [handshake.sake.formal.claims.listen_end_matches_rules,
    handshake.sake.formal.environment.harness.public_context,
    handshake.sake.formal.environment.harness.same_transcript,
    handshake.sake.protocol.Context.new,
    core.option.Option.map_or_else,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript,
    handshake.sake.protocol.Context.new.closure.Insts.CoreOpsFunctionFnOnceTupleTranscript.call_once,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript,
    handshake.sake.protocol.Context.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleModes1Transcript.call_once,
    transcript.Transcript.commit,
    handshake.sake.protocol.Context.into_parts,
    handshake.sake.protocol.Version.early,
    handshake.sake.protocol.Version.commit_names_for_formal,
    handshake.sake.protocol.Syn.new,
    handshake.sake.protocol.Syn.into_parts,
    handshake.sake.protocol.SynAck.new,
    handshake.sake.protocol.SynAck.into_parts,
    handshake.sake.protocol.Ack.new,
    handshake.sake.protocol.Ack.impl.confirmation,
    handshake.sake.protocol.DialState.impl.dk,
    handshake.sake.protocol.DialState.impl.peer_identity,
    handshake.sake.protocol.DialState.impl.transcript,
    handshake.sake.protocol.DialState.impl.ok_timestamps,
    handshake.sake.protocol.ListenState.new,
    handshake.sake.protocol.ListenState.impl.transcript,
    Version.transcript,
    handshake.signed.start_transcript,
    core.convert.IntoFrom.into, commonware_codec.mode.Mode.Insts.CoreConvertFromVersion,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary.confirmation,
    Scheme.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTranscriptBlake3Summary.same,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    transcript.Summary.Insts.CoreCmpPartialEqSummary,
    handshake.sake.protocol.listen_end,
    handshake.sake.formal.environment.rules.listen_end,
    hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17,
    same_summary_refl f10 hf10]
  obtain ⟨⟨ns, now, start, stop, version, loc, remote, local_name, peer_name⟩, conf⟩ := input
  cases version <;> rcases hm : f8 _ with _ | modes <;>
    simp [hm, Array.to_slice_mut, same_summary_refl f10 hf10] <;>
    split_ifs <;> simp_all [same_summary_refl f10 hf10]

end sake_public
