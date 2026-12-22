module

public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.MultiExtract

/-! # `verify_range_binding` and `verify_multi_binding` return `true`

Proves `verify_range_binding` and `verify_multi_binding` of
`storage/src/merkle/formal/claims.rs`: once production's public verifiers accept both proofs, the
roots they rebuilt are those of `range_root` and `multi_root` (`Surface.lean`), on the inputs the
claims pass them (for multi-proofs, the inputs `Proof::multi_inputs` returns, which the claim
computes with the same call), and `extract_range` and `extract_multi` find the collision.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model environment.extract

variable {F H D E PT NT PHT : Type _} {FI : merkle.Family F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- The indices that `merkle_preconditions` returns are those of `input.location` in both ranges,
which hold it and give different elements there. -/
@[step] theorem merkle_preconditions.spec {DI : commonware_cryptography.Digest D}
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (input : claims.inputs.VerifyRangeBinding F D E) :
    merkle_preconditions FI DI AE input ⦃ o => ∀ i j, o = some (i, j) →
      ∃ (ina : input.a.start.1.val ≤ input.location.val ∧
          input.location.val - input.a.start.1.val < (alloc.vec.Vec.deref input.a.elements).length)
        (inb : input.b.start.1.val ≤ input.location.val ∧
          input.location.val - input.b.start.1.val < (alloc.vec.Vec.deref input.b.elements).length),
        i.val = input.location.val - input.a.start.1.val ∧
        j.val = input.location.val - input.b.start.1.val ∧
        elemF (leafBytes_blanket ae) ((alloc.vec.Vec.deref input.a.elements).val[input.location.val -
            input.a.start.1.val]'ina.2) ≠
          elemF (leafBytes_blanket ae) ((alloc.vec.Vec.deref input.b.elements).val[input.location.val -
            input.b.start.1.val]'inb.2) ⦄ := by
  have hca : (UScalar.cast .U64 input.a.elements.len).val = input.a.elements.length := by
    simp [alloc.vec.Vec.len]
  have hcb : (UScalar.cast .U64 input.b.elements.len).val = input.b.elements.length := by
    simp [alloc.vec.Vec.len]
  have cast_a : ∀ x : Std.U64, x.val < input.a.elements.length →
      (UScalar.cast .Usize x).val = x.val := fun x h =>
    cast_usize_val (alloc.vec.Vec.deref input.a.elements) x (by simpa [alloc.vec.Vec.deref])
  have cast_b : ∀ x : Std.U64, x.val < input.b.elements.length →
      (UScalar.cast .Usize x).val = x.val := fun x h =>
    cast_usize_val (alloc.vec.Vec.deref input.b.elements) x (by simpa [alloc.vec.Vec.deref])
  have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := fun e => by
    rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp
  unfold merkle_preconditions
  step*
  have hi := cast_a i4 (by scalar_tac)
  have hj := cast_b i7 (by scalar_tac)
  intro i j' h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨⟨by scalar_tac, by simp [alloc.vec.Vec.deref]; scalar_tac⟩,
    ⟨by scalar_tac, by simp [alloc.vec.Vec.deref]; scalar_tac⟩, by scalar_tac, by scalar_tac,
    fun h => ‹¬b = true› (b_post.mpr ?_)⟩
  subst t_post t1_post s_post s1_post
  simp only [alloc.vec.Vec.deref] at h
  simpa [i10_post, j_post, hi, hj, i4_post, i7_post, sa_post, sb_post] using h

set_option maxHeartbeats 4000000 in
theorem verify_range_binding_true {AE : core.convert.AsRef E (Slice Std.U8)}
    (ret : surface.Returns FI HI) (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (hasher : H)
    (input : claims.inputs.VerifyRangeBinding F D E) :
    claims.verify_range_binding FI HI AE hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret hasher
  obtain ⟨root, location, ⟨proofA, startA, eaV⟩, ⟨proofB, startB, ebV⟩⟩ := input
  obtain ⟨xa, hxa, hxap⟩ := spec_exists (range_root_listed law (leafBytes_blanket ae) proofA.leaves.1
    proofA.inactive_peaks startA.1 (UScalar.cast .U64 (alloc.vec.Vec.deref eaV).len)
    (alloc.vec.Vec.deref eaV) proofA.digests.deref)
  obtain ⟨xb, hxb, hxbp⟩ := spec_exists (range_root_listed law (leafBytes_blanket ae) proofB.leaves.1
    proofB.inactive_peaks startB.1 (UScalar.cast .U64 (alloc.vec.Vec.deref ebV).len)
    (alloc.vec.Vec.deref ebV) proofB.digests.deref)
  obtain ⟨ra, ua⟩ := xa
  obtain ⟨rb, ub⟩ := xb
  obtain ⟨rfl, hla⟩ := hxap
  obtain ⟨rfl, hlb⟩ := hxbp
  unfold claims.verify_range_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, Std.bind_ok, lift]
  rw [hxa]
  simp only [Std.bind_ok, uncurry]
  rw [hxb]
  simp only [Std.bind_ok, uncurry]
  step with merkle_preconditions.spec ae
  rcases o with _ | ⟨i, j⟩
  · simp
  obtain ⟨ina, inb, hi, hj, differ⟩ := o_post i j rfl
  generalize alloc.vec.Vec.deref eaV = ea at *
  generalize alloc.vec.Vec.deref ebV = eb at *
  have hca := cast_len_u64 ea
  have hcb := cast_len_u64 eb
  have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := fun e => by
    rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp
  step*
  step with surface.verify_range_inclusion.spec ret ae proofA hasher startA ea root
    (by scalar_tac)
  split
  · step with surface.verify_range_inclusion.spec ret ae proofB hasher startB eb root
      (by scalar_tac)
    split
    · obtain ⟨ra', hra', -⟩ := b1_post ‹_›
      obtain ⟨rb', hrb', -⟩ := b2_post ‹_›
      rw [hxa] at hra'
      rw [hxb] at hrb'
      simp only [ok.injEq, Prod.mk.injEq, and_true] at hra' hrb'
      subst hra' hrb'
      obtain ⟨La, ua, fa, hla', hfa, rfl⟩ := hla ra' rfl
      obtain ⟨Lb, ub, fb, hlb', hfb, rfl⟩ := hlb rb' rfl
      step*
      have ea_eq : a = elemF (leafBytes_blanket ae) (ea.val[location.val - startA.1.val]'ina.2) := by
        rw [a_post, t_post]; congr 1; simp [hi]
      have eb_eq : b = elemF (leafBytes_blanket ae) (eb.val[location.val - startB.1.val]'inb.2) := by
        rw [b_post, t1_post]; congr 1; simp [hj]
      rw [ea_eq, eb_eq]
      step with extract_range.spec law (leafBytes_blanket ae) location proofA.leaves.1 proofB.leaves.1 startA.1
        startB.1 proofA.inactive_peaks proofB.inactive_peaks ea eb proofA.digests.deref
        proofB.digests.deref La Lb ua ub fa fb hla' hlb' hfa hfb (b3_post.mp ‹_›) ina inb differ
      rw [← ea_eq, ← eb_eq] at *
      step*
    · simp
  · simp

/-- A root that `multi_root` returns is the one its model computes. -/
theorem multi_root_some {N : Type _} {H : element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful H AD nodes)
    {AE : merkle.proof.LeafBytes E}
    (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))
    {leaves : Std.U64} {inactive : Std.Usize} {inputs : multi.Multi E D} {r : D}
    (h : multi.multi_root H AE AD nodes leaves inactive inputs = ok (some r)) :
    (multiListN law ae leaves inputs).bind (fun l =>
      (foldPeaksN law l inactive.val).map (commitF law leaves inactive)) = some r := by
  obtain ⟨o, ho, hpost⟩ := spec_exists (multi_root.spec law ae leaves inactive inputs)
  rw [h, ok.injEq] at ho
  rw [ho]
  exact hpost.symm

set_option maxHeartbeats 4000000 in
theorem verify_multi_binding_true {AE : core.convert.AsRef E (Slice Std.U8)}
    (ret : surface.Returns FI HI) (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (hasher : H)
    (input : claims.inputs.VerifyMultiBinding F D E) :
    claims.verify_multi_binding FI HI AE hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret hasher
  have ae' : ∀ s, ∃ s',
      (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
        ok s' := fun s => ⟨s, rfl⟩
  obtain ⟨root, location, ⟨proofA, eaV⟩, ka, ⟨proofB, ebV⟩, kb⟩ := input
  unfold claims.verify_multi_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, Std.bind_ok, lift]
  generalize alloc.vec.Vec.deref eaV = ea
  generalize alloc.vec.Vec.deref ebV = eb
  step*
  obtain ⟨pa, rfl⟩ : ∃ pa, o = some pa := by cases o <;> simp_all
  obtain ⟨pb, rfl⟩ : ∃ pb, o1 = some pb := by cases o1 <;> simp_all
  step with surface.verify_multi_inclusion.spec ret ae proofA hasher ea root (by scalar_tac) pa
    o_post (by scalar_tac)
  split
  · step with surface.verify_multi_inclusion.spec ret ae proofB hasher eb root (by scalar_tac) pb
      o1_post (by scalar_tac)
    split
    · obtain ⟨LA, XA, QA, rA, hinA, hrootA, -⟩ := b2_post ‹_›
      obtain ⟨LB, XB, QB, rB, hinB, hrootB, -⟩ := b3_post ‹_›
      obtain ⟨oA, hoA, hvA⟩ := spec_exists (surface.multi_inputs.spec ret
        (DI := HI.commonware_cryptographyDigestInst) ae proofA ea _ pa o_post (by scalar_tac))
      rw [hinA, ok.injEq] at hoA
      subst hoA
      obtain ⟨hLA, hXA⟩ := hvA LA XA QA rfl
      obtain ⟨oB, hoB, hvB⟩ := spec_exists (surface.multi_inputs.spec ret
        (DI := HI.commonware_cryptographyDigestInst) ae proofB eb _ pb o1_post (by scalar_tac))
      rw [hinB, ok.injEq] at hoB
      subst hoB
      obtain ⟨hLB, hXB⟩ := hvB LB XB QB rfl
      rw [hinA]
      simp only [Std.bind_ok, uncurry]
      rw [hinB]
      simp only [Std.bind_ok, uncurry]
      have hsA := multi_root_some law (leafBytes_blanket ae') hrootA
      have hsB := multi_root_some law (leafBytes_blanket ae') hrootB
      have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := fun e => by
        rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp
      have h_as_ref' : ∀ s, (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s ⦃ s' => s' = s ⦄ :=
        fun s => by simp [Shared0T.Insts.CoreConvertAsRef.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref]
      have hae' := leafBytes_blanket ae'
      step*
      rw [‹o4 = some ra›] at o4_post
      rw [‹o5 = some rb›] at o5_post
      obtain ⟨LA', hLA', hra⟩ := Option.bind_eq_some_iff.mp o4_post.symm
      obtain ⟨fa, hfa, rfl⟩ := Option.map_eq_some_iff.mp hra
      obtain ⟨LB', hLB', hrb⟩ := Option.bind_eq_some_iff.mp o5_post.symm
      obtain ⟨fb, hfb, rfl⟩ := Option.map_eq_some_iff.mp hrb
      have hka1 : ka.val < ea.length := by scalar_tac
      have hkb1 : kb.val < eb.length := by scalar_tac
      have hka : ∃ h : ka.val < LA.deref.length,
          (LA.deref.val[ka.val]'h).val = location.val := by
        have hv : LA.deref.val = ea.val.map (fun x => x.1.1) := by rw [deref_val, hLA]
        refine ⟨by simp only [Slice.length, hv, List.length_map]; exact hka1, ?_⟩
        simp only [hv, List.getElem_map]
        rw [← l_post]
        simpa using ‹¬(l.1 != location) = true›
      have hkb : ∃ h : kb.val < LB.deref.length,
          (LB.deref.val[kb.val]'h).val = location.val := by
        have hv : LB.deref.val = eb.val.map (fun x => x.1.1) := by rw [deref_val, hLB]
        refine ⟨by simp only [Slice.length, hv, List.length_map]; exact hkb1, ?_⟩
        simp only [hv, List.getElem_map]
        rw [← l1_post]
        simpa using ‹¬(l1.1 != location) = true›
      have hE : ∀ s, elemF (leafBytes_blanket ae') s = s := fun s => by
        rw [elemF_blanket ae']
        have h1 : (Shared0T.Insts.CoreConvertAsRef
            (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s = ok s := rfl
        have h2 := Classical.choose_spec (ae' s)
        exact Eq.mp ok.injEq (h2.symm.trans h1)
      have hea : ka.val < XA.deref.val.length := by simp [deref_val, hXA]; exact hka1
      have heb : kb.val < XB.deref.val.length := by simp [deref_val, hXB]; exact hkb1
      have ea_eq : a = elemF (leafBytes_blanket ae') (XA.deref.val[ka.val]'hea) := by
        rw [hE, a_post]; simp [deref_val]
      have eb_eq : b4 = elemF (leafBytes_blanket ae') (XB.deref.val[kb.val]'heb) := by
        rw [hE, b4_post]; simp [deref_val]
      have differ : elemF (leafBytes_blanket ae') (XA.deref.val[ka.val]'hea) ≠
          elemF (leafBytes_blanket ae') (XB.deref.val[kb.val]'heb) := by
        rw [← ea_eq, ← eb_eq]; exact fun h => ‹¬b5 = true› (b5_post.mpr h)
      rw [ea_eq, eb_eq]
      step with extract_multi.spec law (leafBytes_blanket ae') location proofA.leaves.1 proofB.leaves.1
        proofA.inactive_peaks proofB.inactive_peaks _ _ LA' LB' fa fb hLA' hLB' hfa hfb
        (b6_post.mp ‹_›) ka.val kb.val hka hkb (fun h1 h2 => differ) hea heb
      obtain ⟨c, hc, coll⟩ := o6_post hea heb
      rw [hc]
      simp only
      rw [← ea_eq, ← eb_eq] at coll
      step*
    · simp
  · simp

end commonware_storage.merkle.formal
