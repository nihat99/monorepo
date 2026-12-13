module

public import CommonwareMerkle.Surface
public import CommonwareMerkle.MultiClaim

/-! # `verify_range_binding` and `verify_multi_binding` return `true`

Proves `verify_range_binding` and `verify_multi_binding` of
`storage/src/merkle/formal/claims.rs`: once the public verifiers accept both proofs, the roots
they rebuilt are those of `range_root` and `multi_root` (`Surface.lean`), and the proofs of
`range_binding` and `multi_binding` apply. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open formal_hash (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model environment.extract

variable {F H D E : Type _} {FI : merkle.Family F} {HI : merkle.hasher.Hasher H F D}

set_option maxHeartbeats 4000000 in
theorem verify_range_binding_true {AE : core.convert.AsRef E (Slice Std.U8)}
    {PE : core.cmp.PartialEq D D} {AD : core.convert.AsRef D (Slice Std.U8)}
    (ret : pipeline.Returns FI HI) (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (pe : ∀ a b, ∃ v, PE.eq a b = ok v) (ad : ∀ d, ∃ s, AD.as_ref d = ok s) (hasher : H)
    (input : claims.inputs.VerifyRangeBinding F D E) :
    claims.verify_range_binding FI HI AE PE AD hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret ad hasher
  obtain ⟨root, location, ⟨proofA, startA, eaV⟩, ⟨proofB, startB, ebV⟩⟩ := input
  obtain ⟨xa, hxa, hxap⟩ := spec_exists (range_root_listed law ae proofA.leaves.1
    proofA.inactive_peaks startA.1 (UScalar.cast .U64 (alloc.vec.Vec.deref eaV).len)
    (alloc.vec.Vec.deref eaV) proofA.digests.deref)
  obtain ⟨xb, hxb, hxbp⟩ := spec_exists (range_root_listed law ae proofB.leaves.1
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
  generalize alloc.vec.Vec.deref eaV = ea at *
  generalize alloc.vec.Vec.deref ebV = eb at *
  have hca := cast_len_u64 ea
  have hcb := cast_len_u64 eb
  step*
  all_goals try (have := cast_usize_val ea i12 (by scalar_tac); scalar_tac)
  all_goals try (have := cast_usize_val eb i14 (by scalar_tac); scalar_tac)
  step with surface.verify_range_inclusion.spec ret ae pe ad proofA hasher startA ea root
    (by scalar_tac)
  split
  · step with surface.verify_range_inclusion.spec ret ae pe ad proofB hasher startB eb root
      (by scalar_tac)
    split
    · obtain ⟨ra', hra', -⟩ := b2_post ‹_›
      obtain ⟨rb', hrb', -⟩ := b3_post ‹_›
      rw [hxa] at hra'
      rw [hxb] at hrb'
      simp only [ok.injEq, Prod.mk.injEq, and_true] at hra' hrb'
      subst hra' hrb'
      obtain ⟨La, ua, fa, hla', hfa, rfl⟩ := hla ra' rfl
      obtain ⟨Lb, ub, fb, hlb', hfb, rfl⟩ := hlb rb' rfl
      step*
      have ina : startA.1.val ≤ location.val ∧ location.val - startA.1.val < ea.length := by
        scalar_tac
      have inb : startB.1.val ≤ location.val ∧ location.val - startB.1.val < eb.length := by
        scalar_tac
      have h12 : (UScalar.cast .Usize i12).val = location.val - startA.1.val := by
        rw [cast_usize_val ea i12 (by scalar_tac)]; scalar_tac
      have h14 : (UScalar.cast .Usize i14).val = location.val - startB.1.val := by
        rw [cast_usize_val eb i14 (by scalar_tac)]; scalar_tac
      have ea_eq : a = elemF ae (ea.val[location.val - startA.1.val]'ina.2) := by
        rw [a_post, t_post]; congr 1; simp [h12]
      have eb_eq : b = elemF ae (eb.val[location.val - startB.1.val]'inb.2) := by
        rw [b_post, t1_post]; congr 1; simp [h14]
      have differ : elemF ae (ea.val[location.val - startA.1.val]'ina.2) ≠
          elemF ae (eb.val[location.val - startB.1.val]'inb.2) := by
        rw [← ea_eq, ← eb_eq]; exact fun h => ‹¬b1 = true› (b1_post.mpr h)
      rw [ea_eq, eb_eq]
      step with extract_range.spec law ae location proofA.leaves.1 proofB.leaves.1 startA.1
        startB.1 proofA.inactive_peaks proofB.inactive_peaks ea eb proofA.digests.deref
        proofB.digests.deref La Lb ua ub fa fb hla' hlb' hfa hfb (b4_post.mp ‹_›) ina inb differ
      rw [← ea_eq, ← eb_eq] at *
      step*
    · simp
  · simp

/-- A root that `multi_root` returns is the one its model computes. -/
theorem multi_root_some {N : Type _} {H : element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful H AD nodes)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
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
    {CE : core.clone.Clone E} {PE : core.cmp.PartialEq D D}
    {AD : core.convert.AsRef D (Slice Std.U8)} (ret : pipeline.Returns FI HI)
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (ce : ∀ e, ∃ v, CE.clone e = ok v)
    (pe : ∀ a b, ∃ v, PE.eq a b = ok v) (ad : ∀ d, ∃ s, AD.as_ref d = ok s) (hasher : H)
    (input : claims.inputs.VerifyMultiBinding F D E) :
    claims.verify_multi_binding FI HI AE CE PE AD hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret ad hasher
  obtain ⟨root, location, ⟨proofA, eaV⟩, ka, ⟨proofB, ebV⟩, kb⟩ := input
  unfold claims.verify_multi_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, Std.bind_ok, lift]
  generalize alloc.vec.Vec.deref eaV = ea
  generalize alloc.vec.Vec.deref ebV = eb
  step*
  step with surface.verify_multi_inclusion.spec ret ae pe ad ce proofA hasher ea root
    (by scalar_tac)
  split
  · step with surface.verify_multi_inclusion.spec ret ae pe ad ce proofB hasher eb root
      (by scalar_tac)
    split
    · obtain ⟨LsA, psA, LA, QA, XA, rA, hLsA, hpsA, hlenA, hLA, hXA, hQA, hrootA, -⟩ :=
        b_post ‹_›
      obtain ⟨LsB, psB, LB, QB, XB, rB, hLsB, hpsB, hlenB, hLB, hXB, hQB, hrootB, -⟩ :=
        b1_post ‹_›
      step with surface.multi_inputs.spec ret.multi_proof_positions ce proofA.leaves ea
      obtain ⟨la, xa, qa, rfl, hla, hxa, hqa⟩ := o_post LsA psA hLsA hpsA
      obtain rfl : la = LA := alloc.vec.Vec.ext _ _ (by rw [hla, hLA])
      obtain rfl : xa = XA := alloc.vec.Vec.ext _ _ (by rw [hxa, hXA])
      obtain rfl : qa = QA := alloc.vec.Vec.ext _ _ (by rw [hqa, hQA])
      simp only [uncurry]
      step with surface.multi_inputs.spec ret.multi_proof_positions ce proofB.leaves eb
      obtain ⟨lb, xb, qb, rfl, hlb, hxb, hqb⟩ := o1_post LsB psB hLsB hpsB
      obtain rfl : lb = LB := alloc.vec.Vec.ext _ _ (by rw [hlb, hLB])
      obtain rfl : xb = XB := alloc.vec.Vec.ext _ _ (by rw [hxb, hXB])
      obtain rfl : qb = QB := alloc.vec.Vec.ext _ _ (by rw [hqb, hQB])
      simp only [uncurry]
      -- The verifiers' roots are those the claim rebuilds.
      have hsA := multi_root_some law ae hrootA
      have hsB := multi_root_some law ae hrootB
      step*
      -- The roots fold and commit the listed peaks.
      rw [‹o2 = some ra›] at o2_post
      rw [‹o3 = some rb›] at o3_post
      obtain ⟨LA, hLA', hra⟩ := Option.bind_eq_some_iff.mp o2_post.symm
      obtain ⟨fa, hfa, rfl⟩ := Option.map_eq_some_iff.mp hra
      obtain ⟨LB, hLB', hrb⟩ := Option.bind_eq_some_iff.mp o3_post.symm
      obtain ⟨fb, hfb, rfl⟩ := Option.map_eq_some_iff.mp hrb
      -- The location's index in each proof.
      have hka1 : ka.val < ea.length := by scalar_tac
      have hkb1 : kb.val < eb.length := by scalar_tac
      have hka : ∃ h : ka.val < la.deref.length,
          (la.deref.val[ka.val]'h).val = location.val := by
        have hv : la.deref.val = ea.val.map (fun x => x.1.1) := by
          rw [deref_val, hla, hLsA]; exact List.map_map ..
        refine ⟨by simp only [Slice.length, hv, List.length_map]; exact hka1, ?_⟩
        simp only [hv, List.getElem_map]
        rw [← l_post]
        simpa using ‹¬(l.1 != location) = true›
      have hkb : ∃ h : kb.val < lb.deref.length,
          (lb.deref.val[kb.val]'h).val = location.val := by
        have hv : lb.deref.val = eb.val.map (fun x => x.1.1) := by
          rw [deref_val, hlb, hLsB]; exact List.map_map ..
        refine ⟨by simp only [Slice.length, hv, List.length_map]; exact hkb1, ?_⟩
        simp only [hv, List.getElem_map]
        rw [← l1_post]
        simpa using ‹¬(l1.1 != location) = true›
      have hea : ka.val < xa.deref.val.length := by simp [deref_val, hxa]; exact hka1
      have heb : kb.val < xb.deref.val.length := by simp [deref_val, hxb]; exact hkb1
      have ea_eq : a = elemF ae (xa.deref.val[ka.val]'hea) := by
        rw [a_post, t_post]; simp [deref_val]
      have eb_eq : b2 = elemF ae (xb.deref.val[kb.val]'heb) := by
        rw [b2_post, t1_post]; simp [deref_val]
      have differ : elemF ae (xa.deref.val[ka.val]'hea) ≠ elemF ae (xb.deref.val[kb.val]'heb) := by
        rw [← ea_eq, ← eb_eq]; exact fun h => ‹¬b3 = true› (b3_post.mpr h)
      rw [ea_eq, eb_eq]
      step with extract_multi.spec law ae location proofA.leaves.1 proofB.leaves.1
        proofA.inactive_peaks proofB.inactive_peaks _ _ LA LB fa fb hLA' hLB' hfa hfb
        (b4_post.mp ‹_›) ka.val kb.val hka hkb (fun h1 h2 => differ) hea heb
      obtain ⟨c, hc, coll⟩ := o4_post hea heb
      rw [hc]
      simp only
      rw [← ea_eq, ← eb_eq] at coll
      step*
    · simp
  · simp

end commonware_storage.merkle.formal
