module

public import CommonwareStorage.Merkle.MultiProof
public import CommonwareStorage.Merkle.MultiSelects
public import CommonwareStorage.Merkle.MultiReject
public import CommonwareStorage.Merkle.MultiSortNodes

/-! # `multi_completeness` returns `true`

Proves `multi_completeness` of `storage/src/merkle/formal/claims.rs`. The honest root and nodes
are those `range_root` gives from all the leaves (`range_root_full` in `HonestNodes.lean`). The
positions `multi_proof_positions` selects are those of the nodes `multi_root` reads
(`multi_proof_positions.reads` in `MultiPositions.lean`), which are honest nodes, each listed
once, so `honest_multi_proof` finds a digest for each and the positions ascend; from those digests
`multi_root` rebuilds the honest peaks (`multiListN_reads` in `MultiWitness.lean`), and
`verify_multi_inclusion` accepts (`verify_multi_inclusion.accepts` in `MultiProof.lean`).
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model

variable {F H D E PT NT PHT : Type _} {FI : merkle.Family F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- `reflexive` is `D`'s `==` of a digest with itself. -/
@[step] theorem reflexive.spec (ret : surface.Returns FI HI) (d : D) :
    claims.terms.reflexive
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst
      d ⦃ b => HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
        d d = ok b ⦄ := by
  obtain ⟨v, hv⟩ := ret.eq d d
  unfold claims.terms.reflexive
  simp [core.cmp.impls.PartialEqShared.eq, hv]


/-- A strictly ascending list has no duplicates. -/
theorem nodup_of_asc (l : List Std.U64) (h : AscFrom l 0) : l.Nodup := by
  have s := sorted_of_asc l h
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have := s i j hij hj
  rw [e] at this
  omega

/-- A list without duplicates that ascends ascends strictly. -/
theorem asc_of_sorted_nodup (l : List Std.U64) (hp : l.Pairwise (fun a b => a.val ≤ b.val))
    (hn : l.Nodup) : AscFrom l 0 := by
  intro j hj _
  have h1 := List.pairwise_iff_getElem.mp hp j (j + 1) (by omega) hj (by omega)
  have h2 := List.pairwise_iff_getElem.mp hn j (j + 1) (by omega) hj (by omega)
  have : (l[j]'(by omega)).val ≠ (l[j + 1]'hj).val := fun e => h2 (UScalar.eq_of_val_eq e)
  omega

/-- `filterMap` of a function that finds a value for every entry. -/
theorem filterMap_getD {α β : Type _} (f : α → Option β) (d : β) (l : List α)
    (h : ∀ x ∈ l, ∃ y, f x = some y) : l.filterMap f = l.map (fun x => (f x).getD d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨y, hy⟩ := h a (by simp)
    simp [List.filterMap_cons, hy, ih (fun x hx => h x (by simp [hx]))]

/-- The identity `as_ref` of byte slices. -/
theorem elemF_bytes (ae' : ∀ s, ∃ s',
      (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
        ok s') (s : Slice Std.U8) : elemF (leafBytes_blanket ae') s = s := by
  rw [elemF_blanket ae']
  have h1 : (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
      ok (Classical.choose (ae' s)) := Classical.choose_spec (ae' s)
  have h2 : (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
      ok s := rfl
  exact Eq.mp ok.injEq (h1.symm.trans h2)

/-- The bytes of the elements, read as byte slices, are the bytes of the elements. -/
theorem elemOf_bytes {AE : merkle.proof.LeafBytes E}
    (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))
    (ae' : ∀ s, ∃ s',
      (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
        ok s') (els : List E) :
    elemOf (leafBytes_blanket ae') (els.map (elemF ae)) = elemOf ae els := by
  funext i
  unfold elemOf
  by_cases h : i < els.length
  · rw [dif_pos (by simpa using h), dif_pos h]
    simp only [List.getElem_map]
    exact elemF_bytes ae' _
  · simp [h]

set_option maxHeartbeats 4000000 in
theorem multi_completeness_true {AE : core.convert.AsRef E (Slice Std.U8)}
    (ret : surface.Returns FI HI) (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (hasher : H)
    (input : claims.inputs.MultiCompleteness F E) :
    claims.multi_completeness FI HI AE hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret hasher
  obtain ⟨inactive, elementsV, chosenV⟩ := input
  unfold claims.multi_completeness
  dsimp only
  generalize alloc.vec.Vec.deref elementsV = elements
  generalize alloc.vec.Vec.deref chosenV = chosen
  step*
  subst nodes_post
  have hleaves : leaves.val = elements.length := by
    rw [leaves_post]; exact cast_len_u64 elements
  have hmax : elements.length ≤ Usize.max / 4 := by scalar_tac
  have hne : chosen.length ≠ 0 := fun h => ‹¬chosen.len = 0#usize› ((slice_len_zero _).mpr h)
  have hsel := b_post.mp ‹b = true›
  have hpos : 0 < leaves.val := by
    have := (hsel 0 (by omega) (Nat.zero_le _)).1
    omega
  step with range_root_full law (leafBytes_blanket ae) leaves inactive elements s
    (alloc.vec.Vec.new (Std.U64 × D)) hleaves hpos (by simp [s_post])
    (by simp [alloc.vec.Vec.new]; scalar_tac) as ⟨ r, honest_nodes, hr ⟩
  cases r with
  | Err e => rcases hr with rfl | rfl <;> simp
  | Ok honest =>
    simp only at hr ⊢
    obtain ⟨peaks, hpk, hsmall, hvalid, hroot, hcol⟩ := hr
    have hels : elements.length ≤ U64.max := by scalar_tac
    step*
    have ae' : ∀ s, ∃ s',
        (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref s =
          ok s' := fun s => ⟨s, rfl⟩
    have heqr := b2_post
    rw [‹b2 = true›] at heqr
    have hasc : AscFrom sorted_positions.deref.val 0 :=
      not_not.mp fun h => ‹¬b1 = true› (b1_post.mpr h)
    have hlenS : sorted_positions.val.length = sorted_digests.val.length := sorted_positions_post
    -- the honest nodes, sorted
    let M : multi.Multi E D :=
      ⟨sorted_positions.deref, elements, sorted_positions.deref, sorted_digests.deref⟩
    have hLM : Lists M (sorted_positions.val.zip sorted_digests.val) :=
      ⟨by simp only [M, deref_val]; rw [List.map_fst_zip (le_of_eq hlenS)],
        by simp only [M, deref_val]; rw [List.map_snd_zip (le_of_eq hlenS.symm)], hasc⟩
    set el := elemOf (leafBytes_blanket ae) elements.val with hel
    have hlook : ∀ e ∈ peakEntriesN law el peaks.val,
        surface.lookupN sorted_positions.deref sorted_digests.deref e.1.val = some e.2 := by
      intro e he
      have hm : e ∈ sorted_positions.val.zip sorted_digests.val := by
        apply sorted_positions_post2
        simp only [List.drop_zero, deref_val, hcol]
        exact List.mem_append_right _ (peakEntriesN_below law _ _ e he)
      exact witnessN_entry M _ hLM e.1 e.2 hm
    -- each honest node once
    have hnodupS : ((sorted_positions.val.zip sorted_digests.val).map Prod.fst).Nodup := by
      rw [List.map_fst_zip (le_of_eq hlenS)]
      have := nodup_of_asc _ hasc
      simpa [deref_val] using this
    have hnodupB : ((peakBelowN law el peaks.val).map Prod.fst).Nodup := by
      have := (sorted_positions_post3.map Prod.fst).nodup_iff.mp hnodupS
      simpa [deref_val, hcol, alloc.vec.Vec.new] using this
    have hnodupE : ((peakEntriesN law el peaks.val).map Prod.fst).Nodup :=
      ((peakEntriesN_perm law el peaks.val).map Prod.fst).nodup_iff.mpr hnodupB
    -- the selected locations
    set L := chosen.val.map (fun x => x.1.1) with hL
    have hLlen : L.length = chosen.length := by simp [L]
    have hascL : AscFrom L 0 := by
      intro j hj _
      have := (hsel (j + 1) (by simp [L] at hj; exact hj) (Nat.zero_le _)).2.1 (by omega)
      simpa [L] using this
    have hnodupR : ((peakReadsN law el L peaks.val 0).map Prod.fst).Nodup :=
      hnodupE.sublist ((peakReadsN_sublist law el L peaks.val 0).map Prod.fst)
    -- the positions production selects
    let S : Slice (merkle.location.Location F) :=
      Slice.from (chosen.val.map Prod.fst) (by simp)
    have hSv : S.val = chosen.val.map Prod.fst := Slice.from_val _ _
    have hSL : S.val.map (fun x => x.1) = L := by rw [hSv, List.map_map]; rfl
    have hpk' : FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks FI HI
        { hasher, family := () } leaves = ok (some peaks) := by
      rw [← hpk]; exact Classical.choose_spec (law.peaks_ok leaves)
    obtain ⟨r0, hr0, hps⟩ := spec_exists (surface.multi_proof_positions.reads ret hasher law el
      (leaves, ()) S peaks hpk' hvalid hsmall
      (by show S.val.length < _; rw [hSv, List.length_map]; scalar_tac)
      (by show S.val.length ≠ 0; rw [hSv, List.length_map]; exact hne) (by rw [hSL]; exact hascL)
      (fun x hx => by
        rw [hSv] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        have := (hsel j hj (Nat.zero_le _)).1
        simp only at this ⊢
        omega))
    obtain ⟨ps, rfl, hpsperm, hpssorted⟩ := hps
    rw [hSL] at hpsperm
    have hall : ∀ q ∈ ps.val, ∃ d,
        surface.lookupN sorted_positions.deref sorted_digests.deref q.1.val = some d := by
      intro q hq
      have hq' : q.1 ∈ (peakReadsN law el L peaks.val 0).map Prod.fst :=
        hpsperm.subset (List.mem_map_of_mem hq)
      obtain ⟨e, he, he1⟩ := List.mem_map.mp hq'
      exact ⟨e.2, he1 ▸ hlook e ((peakReadsN_sublist law el L peaks.val 0).subset he)⟩
    step with surface.honest_multi_proof.spec HI.commonware_cryptographyDigestInst leaves inactive
      chosen sorted_positions.deref sorted_digests.deref S hSv ps hr0 (sorted_of_asc _ hasc) hall
      as ⟨ o, ds, ho, hds ⟩
    rw [ho]
    simp only
    -- the proof's digests
    let f := fun q : merkle.position.Position F =>
      (surface.lookupN sorted_positions.deref sorted_digests.deref q.1.val).getD honest
    have hds' : ds.val = ps.val.map f := by rw [hds]; exact filterMap_getD _ _ _ hall
    have hdslen : ps.length = ds.length := by
      have := congrArg List.length hds'
      simp only [List.length_map] at this
      simp only [alloc.vec.Vec.length]; omega
    obtain ⟨mi, hmi, hmipost⟩ := spec_exists (surface.multi_inputs.some
      (DI := HI.commonware_cryptographyDigestInst) ae
      { leaves := (leaves, ()), inactive_peaks := inactive, digests := ds } chosen S hSv ps hr0
      hdslen)
    obtain ⟨Lv, Xv, Qv, rfl, hLv, hXv, hQv⟩ := hmipost
    -- the inputs of multi_root, as the verifier passes them
    let els' := elements.val.map (elemF (leafBytes_blanket ae))
    have hel' : elemOf (leafBytes_blanket ae') els' = el := elemOf_bytes (leafBytes_blanket ae) ae' elements.val
    let inputs : multi.Multi (Slice Std.U8) D := ⟨Lv.deref, Xv.deref, Qv.deref, ds.deref⟩
    have hLL : inputs.locations.val = L := by simp only [inputs, deref_val, hLv, hL]
    let entries := ps.val.map (fun q => (q.1, f q))
    have hnodupQ : (ps.val.map (fun x => x.1)).Nodup := hpsperm.nodup_iff.mpr hnodupR
    have hascQ : AscFrom (ps.val.map (fun x => x.1)) 0 :=
      asc_of_sorted_nodup _ hpssorted hnodupQ
    have hl : Lists inputs entries :=
      ⟨by simp [inputs, entries, deref_val, hQv], by simp [inputs, entries, deref_val, hds'],
        by simpa [inputs, deref_val, hQv] using hascQ⟩
    have hent : ∀ e ∈ peakReadsN law (elemOf (leafBytes_blanket ae') els') inputs.locations.val peaks.val 0,
        e ∈ entries := by
      intro e he
      rw [hLL, hel'] at he
      have hq : e.1 ∈ ps.val.map (fun x => x.1) :=
        hpsperm.symm.subset (List.mem_map_of_mem he)
      obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hq
      have hle := hlook e ((peakReadsN_sublist law el L peaks.val 0).subset he)
      refine List.mem_map.mpr ⟨q, hq, ?_⟩
      simp only [f, hq1, hle, Option.getD_some]
    have hc : Chosen (leafBytes_blanket ae') els' inputs := by
      refine ⟨?_, by rw [hLL]; exact hascL, ?_⟩
      · simp [inputs, Slice.length, deref_val, hLv, hXv]
      · intro j hj hc'
        have hj' : j < chosen.length := by simpa [inputs, Slice.length, deref_val, hLv] using hj
        have hs := (hsel j hj' (Nat.zero_le _)).2.2
        rw [hel']
        simp only [inputs, deref_val, hLv, hXv, List.getElem_map]
        rw [elemF_bytes ae']
        exact hs
    have hml := multiListN_reads law (leafBytes_blanket ae') els' leaves inputs peaks hpk hsmall hvalid
      (by simp [els', hleaves]) (by simpa [els'] using hels) entries hl hent hc
      (by simpa [inputs, Slice.length, deref_val, hLv] using hne)
      (fun j hj => by
        have hj' : j < chosen.length := by simpa [inputs, Slice.length, deref_val, hLv] using hj
        have := (hsel j hj' (Nat.zero_le _)).1
        simpa [inputs, deref_val, hLv, els'] using this)
    obtain ⟨mo, hmo, hmo'⟩ := spec_exists (multi_root.spec law (leafBytes_blanket ae') leaves inactive inputs)
    rw [hml, Option.bind_some, hel'] at hmo'
    simp only [honestRootN] at hroot
    rw [hroot] at hmo'
    exact surface.verify_multi_inclusion.accepts ret ae _ hasher chosen honest hne Lv Xv Qv honest
      hmi (hmo.trans (by rw [hmo'])) heqr

end commonware_storage.merkle.formal
