module

public import CommonwareStorage.Merkle.Single
public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.Frame

/-! # What a proof of a keyless operation binds

Proofs of `value_binding` and `commit_binding` in `storage/src/qmdb/formal/claims.rs`: once
production's public range verifier accepts both single-operation proofs, the roots it rebuilt are
those of `range_root` (`Surface.lean`), which `root_digest` gives too (`Single.lean`), so root
binding (`extract_root` in `Pair.lean`) and the injectivity of the encoding (`Frame.lean`)
apply. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.qmdb.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof commonware_storage.qmdb.operation
open claims.terms environment.harness

open commonware_storage.merkle.formal commonware_storage.merkle.formal.environment.extract

variable {F H D PT NT PHT : Type _} {FI : merkle.Family F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- The verifier reads an encoding, a slice of bytes, as itself. -/
abbrev EncAsRef := Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)

theorem enc_as_ref : ∀ s, ∃ s', (EncAsRef).as_ref s = ok s' := fun s => ⟨s, rfl⟩

theorem elemF_enc (s : Slice Std.U8) : elemF enc_as_ref s = s := by
  have h1 : (EncAsRef).as_ref s = ok s := rfl
  have h2 := elem.spec enc_as_ref s
  rw [h1, Std.WP.spec_ok] at h2
  exact h2.symm

/-- Production's range verifier accepts a proof of the one encoding `v` only if `range_root`
returns a root that `eq` matches with `root`, which is the root of `v` at `start` under
`root_digest`'s model `Accepts`. -/
theorem verify_one.spec (ret : surface.Returns FI HI) (proof : merkle.proof.Proof F D) (hasher : H)
    (start : merkle.location.Location F) (els : Slice (Slice Std.U8)) (v : Slice Std.U8)
    (one : els.val = [v]) (root : D) (room : proof.digests.deref.length < Usize.max) :
    merkle.proof.Proof.verify_range_inclusion FI HI.commonware_cryptographyDigestInst HI
      (Shared0T.Insts.CoreConvertAsRef EncAsRef)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (Slice Std.U8))
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT (Slice Std.U8))
      proof hasher start els root ⦃ b => b = true → ∃ r,
        merkle.proof.range.range_root (FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes FI HI)
          EncAsRef ({ hasher, family := () } : merkle.proof.FamilyNodes F H) proof.leaves.1
          proof.inactive_peaks start.1 (UScalar.cast .U64 els.len) els
          proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧
        start.1.val < proof.leaves.1.val ∧
        Accepts (surface.lawful ret hasher) proof.leaves.1 proof.inactive_peaks start.1 v
          proof.digests.deref r ⦄ := by
  have law := surface.lawful ret hasher
  have hone : els.length = 1 := by simp [Slice.length, one]
  apply Std.WP.spec_mono (surface.verify_range_inclusion.spec ret enc_as_ref proof hasher start
    els root (by omega))
  intro b hb hb'
  obtain ⟨r, hr, -⟩ := hb hb'
  refine ⟨r, hr, ?_⟩
  have hrd := range_root_one law enc_as_ref proof.leaves.1 proof.inactive_peaks start.1 els
    proof.digests.deref hone room r _ hr
  have h0 : els.val[0]'(by simp [one]) = v := by simp [one]
  simp only [h0, elemF_enc] at hrd
  obtain ⟨x, hx, hp⟩ := spec_exists (root_digest_iff law proof.leaves.1 proof.inactive_peaks
    start.1 v proof.digests.deref room)
  rw [hrd, ok.injEq] at hx
  subst hx
  exact (hp r).mp rfl

set_option maxHeartbeats 4000000 in
theorem value_binding_true (ret : surface.Returns FI HI) (hasher : H)
    (input : claims.inputs.ValueBinding F D) :
    claims.value_binding FI HI hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret hasher
  obtain ⟨root, location, ⟨oa, pa⟩, ⟨ob, pb⟩⟩ := input
  unfold claims.value_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, Std.bind_ok, lift]
  step*
  have rooma : pa.digests.deref.length < Usize.max := by
    have h := pa.digests.deref.property
    have : pa.digests.len.val ≠ Usize.max := fun e => ‹¬pa.digests.len = core.num.Usize.MAX›
      (UScalar.eq_of_val_eq (by simpa using e))
    simp [alloc.vec.Vec.len] at this
    simp [alloc.vec.Vec.deref]
    scalar_tac
  have roomb : pb.digests.deref.length < Usize.max := by
    have h := pb.digests.deref.property
    have : pb.digests.len.val ≠ Usize.max := fun e => ‹¬pb.digests.len = core.num.Usize.MAX›
      (UScalar.eq_of_val_eq (by simpa using e))
    simp [alloc.vec.Vec.len] at this
    simp [alloc.vec.Vec.deref]
    scalar_tac
  step with verify_one.spec ret pa hasher location ea.deref va.deref (by simp [alloc.vec.Vec.deref, ea_post]) root rooma
  split
  · step with verify_one.spec ret pb hasher location eb.deref vb.deref (by simp [alloc.vec.Vec.deref, eb_post]) root roomb
    split
    · obtain ⟨ra, hra, ina, acca⟩ := b4_post ‹_›
      obtain ⟨rb, hrb, inb, accb⟩ := b5_post ‹_›
      rw [hra]
      simp only [Std.bind_ok, uncurry]
      rw [hrb]
      simp only [Std.bind_ok, uncurry]
      step*
      -- Equal encodings of different operations: the metadata encodings conflict.
      have h : encV oa = encV ob := by
        have := congrArg Slice.val (b7_post.mp ‹_›)
        simpa [alloc.vec.Vec.deref, va_post, vb_post] using this
      rcases encV_inj oa ob h with same | conflict
      · exact absurd (b2_post.mpr same) ‹¬b2 = true›
      · exact r_post.mpr conflict
    · simp
  · simp

set_option maxHeartbeats 4000000 in
theorem commit_binding_true (ret : surface.Returns FI HI) (hasher : H)
    (input : claims.inputs.CommitBinding F D) :
    claims.commit_binding FI HI hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret hasher
  obtain ⟨root, ⟨la, oa, pa⟩, ⟨lb, ob, pb⟩⟩ := input
  unfold claims.commit_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, Std.bind_ok, lift]
  step*
  have rooma : pa.digests.deref.length < Usize.max := by
    have h := pa.digests.deref.property
    have : pa.digests.deref.len.val ≠ Usize.max := fun e =>
      ‹¬pa.digests.deref.len = core.num.Usize.MAX› (UScalar.eq_of_val_eq (by simpa using e))
    simp at this
    scalar_tac
  have roomb : pb.digests.deref.length < Usize.max := by
    have h := pb.digests.deref.property
    have : pb.digests.deref.len.val ≠ Usize.max := fun e =>
      ‹¬pb.digests.deref.len = core.num.Usize.MAX› (UScalar.eq_of_val_eq (by simpa using e))
    simp at this
    scalar_tac
  step with verify_one.spec ret pa hasher la ea.deref va.deref
    (by simp [alloc.vec.Vec.deref, ea_post]) root rooma
  split
  · step with verify_one.spec ret pb hasher lb eb.deref vb.deref
      (by simp [alloc.vec.Vec.deref, eb_post]) root roomb
    split
    · obtain ⟨ra, hra, ina, acca⟩ := b6_post ‹_›
      obtain ⟨rb, hrb, inb, accb⟩ := b7_post ‹_›
      rw [hra]
      simp only [Std.bind_ok, uncurry]
      rw [hrb]
      simp only [Std.bind_ok, uncurry]
      step*
      -- Equal encodings of different commits: the metadata encodings conflict.
      all_goals first
        | (have h : encV oa = encV ob := by
             have := congrArg Slice.val (b9_post.mp ‹_›)
             simpa [alloc.vec.Vec.deref, va_post, vb_post] using this
           rcases encV_inj oa ob h with same | conflict
           · exact absurd (b4_post.mpr same) ‹¬b4 = true›
           · exact r_post.mpr conflict
           done)
        | skip
      -- Otherwise the elements or the sizes differ, and both commits are last, so at one
      -- location if the sizes agree: `extract_root` finds the collision.
      all_goals
        have cond : (va.deref ≠ vb.deref ∧ la.1 = lb.1) ∨ pa.leaves.1 ≠ pb.leaves.1 ∨
            pa.inactive_peaks ≠ pb.inactive_peaks := by
          first
            | exact Or.inr (Or.inr ‹¬pa.inactive_peaks = pb.inactive_peaks›)
            | exact Or.inr (Or.inl ‹¬pa.leaves.1 = pb.leaves.1›)
            | (left
               refine ⟨fun h => ‹¬b9 = true› (b9_post.mpr h), ?_⟩
               have e1 : la.1.val = i1.val := by simpa using ‹¬(la.1 != i1) = true›
               have e2 : lb.1.val = i3.val := by simpa using ‹¬(lb.1 != i3) = true›
               have e3 := congrArg UScalar.val ‹pa.leaves.1 = pb.leaves.1›
               apply UScalar.eq_of_val_eq
               omega)
        try rw [‹pa.leaves.1 = pb.leaves.1›] at cond ina acca
        try rw [‹pa.inactive_peaks = pb.inactive_peaks›] at cond acca
        obtain ⟨c, hc, coll⟩ := o_post cond ra rb ina acca inb accb (b8_post.mp ‹_›)
        simp_all
    · simp
  · simp

end commonware_storage.qmdb.formal
