module

public import CommonwareStorage.Merkle.MultiPositions

/-! # The honest multi-proof and its verification

Specs of `honest_multi_proof` of `storage/src/merkle/formal/environment/model.rs` and of
`locations_of` and `honest_digests`, which it calls: the proof whose digests are those of the honest
nodes at the positions production's `multi_proof_positions` selects. And the converse of
`verify_multi_inclusion.spec` in `Surface.lean`: production's `Proof::verify_multi_inclusion`
accepts when `multi_root`, on the inputs `Proof::multi_inputs` gives, returns a root that `==`
accepts as the given root (`verify_multi_inclusion.accepts`). Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.surface
open commonware_storage.merkle.proof

local notation "NI" => merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position alloc.vec.into_iter.IntoIter

variable {F H D E PT NT PHT : Type _}
variable {FI : merkle.Family F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-- The digest of the node at position `q` among the nodes at the ascending `ps` with digests
`ds`, as `witness` and `honest_digests` find it. -/
def lookupN (ps : Slice Std.U64) (ds : Slice D) (q : Nat) : Option D :=
  match findN ps.val q 0 ps.length with
  | some i => if h : i < ds.length then some (ds.val[i]'h) else none
  | none => none

theorem witnessN_lookupN (inputs : multi.Multi E D) (q : Nat) :
    witnessN inputs q = lookupN inputs.positions inputs.digests q := rfl

/-- `locations_of` appends the locations of `chosen[i..]`. -/
theorem locations_of.spec (chosen : Slice (merkle.location.Location F × E)) (i : Std.Usize)
    (out : alloc.vec.Vec (merkle.location.Location F))
    (room : out.length + (chosen.length - i.val) ≤ Std.Usize.max) :
    formal.environment.model.locations_of FI chosen i out ⦃ out' =>
      out'.val = out.val ++ (chosen.val.drop i.val).map Prod.fst ⦄ := by
  unfold formal.environment.model.locations_of
  dsimp only
  split
  · rw [List.drop_of_length_le (by scalar_tac)]; simp
  · have hi : i.val < chosen.val.length := by scalar_tac
    step as ⟨ l, e, hl ⟩
    step as ⟨ out1, hout1 ⟩
    step as ⟨ i2, hi2 ⟩
    step with locations_of.spec chosen i2 out1 (by
        have := congrArg List.length hout1
        simp only [List.length_append, List.length_singleton] at this
        simp only [alloc.vec.Vec.length, Slice.length] at *
        omega) as ⟨ out', hout' ⟩
    rw [hout', hout1, hi2, List.drop_eq_getElem_cons hi, ← hl]
    simp
termination_by chosen.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `honest_digests` appends the digest `lookupN` finds for each of `selected[i..]`, and returns
`true`, when it finds one for each. -/
theorem honest_digests.spec (C : core.marker.Copy D)
    (selected : Slice (merkle.position.Position F)) (positions : Slice Std.U64)
    (digests : Slice D) (i : Std.Usize) (out : alloc.vec.Vec D)
    (room : out.length + (selected.length - i.val) ≤ Std.Usize.max)
    (hs : Sorted positions.val)
    (hall : ∀ q ∈ selected.val, ∃ d, lookupN positions digests q.1.val = some d) :
    formal.environment.model.honest_digests FI C selected positions digests i out ⦃ b out' =>
      b = true ∧ out'.val = out.val ++
        (selected.val.drop i.val).filterMap (fun q => lookupN positions digests q.1.val) ⦄ := by
  unfold formal.environment.model.honest_digests
  dsimp only
  split
  · rw [List.drop_of_length_le (by scalar_tac)]; simp
  · have hi : i.val < selected.val.length := by scalar_tac
    step as ⟨ p, hp ⟩
    step as ⟨ i2, hi2 ⟩
    step with bsearch.spec positions hs i2 as ⟨ r, hr ⟩
    step as ⟨ o, ho ⟩
    obtain ⟨d, hd⟩ := hall p (by rw [hp]; exact List.getElem_mem _)
    have hf : findN positions.val p.1.val 0 positions.length = o.map UScalar.val := by
      rw [← hi2]
      cases r <;> simp_all
    cases o with
    | none => simp [lookupN, hf] at hd
    | some index =>
      have hlk : lookupN positions digests p.1.val =
          if h : index.val < digests.length then some (digests.val[index.val]'h) else none := by
        simp [lookupN, hf]
      simp only
      split
      · have : ¬ index.val < digests.length := by scalar_tac
        simp [this, hd] at hlk
      · have hlt : index.val < digests.length := by scalar_tac
        step as ⟨ t, ht ⟩
        step as ⟨ out1, hout1 ⟩
        step as ⟨ i5, hi5 ⟩
        step with honest_digests.spec C selected positions digests i5 out1 (by
            have := congrArg List.length hout1
            simp only [List.length_append, List.length_singleton] at this
            simp only [alloc.vec.Vec.length, Slice.length] at *
            omega) hs hall as ⟨ b, out', hb, hout' ⟩
        refine ⟨hb, ?_⟩
        have hl : lookupN positions digests p.1.val = some t := by
          rw [hlk]; simp [hlt, ht]
        rw [hout', hout1, hi5, List.drop_eq_getElem_cons hi, ← hp]
        simp [hl]
termination_by selected.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `honest_multi_proof` is the proof of the leaf count `leaves` and `inactive` inactive peaks whose
digests are those `lookupN` finds at the positions `multi_proof_positions` selects, when it finds
one at each. -/
theorem honest_multi_proof.spec (DI : commonware_cryptography.Digest D) (leaves : Std.U64)
    (inactive : Std.Usize) (chosen : Slice (merkle.location.Location F × E))
    (positions : Slice Std.U64) (digests : Slice D) (S : Slice (merkle.location.Location F))
    (hS : S.val = chosen.val.map Prod.fst) (ps : alloc.vec.Vec (merkle.position.Position F))
    (hps : merkle.proof.multi_proof_positions FI (leaves, ()) S = ok (.Ok ps))
    (hs : Sorted positions.val)
    (hall : ∀ q ∈ ps.val, ∃ d, lookupN positions digests q.1.val = some d) :
    formal.environment.model.honest_multi_proof FI DI leaves inactive chosen positions digests
      ⦃ o => ∃ ds : alloc.vec.Vec D,
        o = some { leaves := (leaves, ()), inactive_peaks := inactive, digests := ds } ∧
        ds.val = ps.val.filterMap (fun q => lookupN positions digests q.1.val) ⦄ := by
  unfold formal.environment.model.honest_multi_proof
  step with locations_of.spec chosen 0#usize (alloc.vec.Vec.new _)
    (by simp [alloc.vec.Vec.length]) as ⟨ locs, hlocs ⟩
  have hd : alloc.vec.Vec.deref locs = S :=
    Slice.ext _ _ (by rw [deref_val, hlocs, hS]; simp [alloc.vec.Vec.new])
  simp only [location_new_eq, hd, hps, Std.bind_ok]
  step with honest_digests.spec DI.coremarkerCopyInst ps.deref positions digests 0#usize
    (alloc.vec.Vec.new _) (by simp [alloc.vec.Vec.length]) hs
    (by rw [deref_val]; exact hall) as ⟨ b, ds, hb, hds ⟩
  rw [hb]
  simp only [ite_true, Std.WP.spec_ok]
  refine ⟨ds, rfl, ?_⟩
  rw [hds]
  simp [alloc.vec.Vec.new, deref_val]

/-- `Proof::multi_inputs` of nonempty elements whose locations `multi_proof_positions` accepts with
one position per digest of the proof: their locations, their bytes and those positions. -/
theorem multi_inputs.some {DI : commonware_cryptography.Digest D}
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (els : Slice (merkle.location.Location F × E))
    (S : Slice (merkle.location.Location F)) (hS : S.val = els.val.map Prod.fst)
    (ps : alloc.vec.Vec (merkle.position.Position F))
    (hps : merkle.proof.multi_proof_positions FI proof.leaves S = ok (.Ok ps))
    (hlen : ps.length = proof.digests.length) :
    merkle.proof.Proof.multi_inputs FI DI AE proof els ⦃ o => ∃ L X Q, o = some (L, X, Q) ∧
      L.val = els.val.map (fun x => x.1.1) ∧
      X.val = els.val.map (fun x => elemF (leafBytes_blanket ae) x.2) ∧
      Q.val = ps.val.map (fun x => x.1) ⦄ := by
  unfold merkle.proof.Proof.multi_inputs merkle.proof.Proof.multi_positions
  step as ⟨i, hi, hi0⟩
  step as ⟨m, hm⟩
  step as ⟨locations, hlen', hlocs⟩
  have hlv : locations.val = els.val.map Prod.fst := by
    rw [hlocs Prod.fst (by
      intro ⟨a, e⟩ _
      simp [merkle.proof.Proof.multi_positions.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationELocation.call_mut]),
      hm, hi, hi0, List.drop_zero]
  have hd : alloc.vec.Vec.deref locations = S := Slice.ext _ _ (by rw [deref_val, hlv, hS])
  simp only [hd, hps, Std.bind_ok]
  have hne : (alloc.vec.Vec.len ps != alloc.vec.Vec.len proof.digests) = false := by
    simp only [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simp only [alloc.vec.Vec.len_val]
    exact hlen
  simp only [hne, Bool.false_eq_true, ite_false]
  obtain ⟨loc1, hloc1_eq, hloc1⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.vecIntoIter locations).map
    (fInst := P.Insts.CoreOpsFunctionFnMutTupleLocationU64 FI)
    (merkle.location.Location.as_u64 FI) (fun x => x.1) (by
      intro ⟨a, u⟩ _
      simp [P.Insts.CoreOpsFunctionFnMutTupleLocationU64.call_mut,
        merkle.location.Location.as_u64])).collect (by
    rw [List.length_map]; exact locations.property))
  have hlv1 : loc1.val = els.val.map (fun x => x.1.1) := by
    rw [hloc1, hlv, List.map_map]; rfl
  obtain ⟨pos1, hpos1_eq, hpos1⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.vecIntoIter ps).map
    (fInst := P.Insts.CoreOpsFunctionFnMutTuplePositionU64 FI)
    (merkle.position.Position.as_u64 FI) (fun x => x.1) (by
      intro ⟨b, u⟩ _
      simp [P.Insts.CoreOpsFunctionFnMutTuplePositionU64.call_mut,
        merkle.position.Position.as_u64])).collect (by
    rw [List.length_map]; exact ps.property))
  have hq : pos1.val = ps.val.map (fun x => x.1) := hpos1
  simp only [alloc.vec.IntoIteratorVec.into_iter,
    core.iter.traits.iterator.Iterator.map.default]
  dsimp only [alloc.vec.into_iter.IntoIter]
  simp only [Std.bind_ok, hloc1_eq, hpos1_eq, core.option.Option.Insts.CoreOpsTry_traitTry.branch_some]
  step as ⟨i5, hi5, hi50⟩
  obtain ⟨sel, hsel_eq, hsel⟩ := spec_exists (((core.iter.traits.iterator.Iterator.Yields.sliceIter i5).map
    (fInst := merkle.proof.Proof.multi_inputs.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationEShared1SliceU8 FI DI AE)
    () (fun x => elemF (leafBytes_blanket ae) x.2) (by
      intro ⟨a, e⟩ _
      have he : AE.as_ref e = ok (elemF (leafBytes_blanket ae) e) := by
        rw [elemF_blanket]; exact Classical.choose_spec (ae e)
      simp [merkle.proof.Proof.multi_inputs.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairLocationEShared1SliceU8.call_mut,
        he])).collect (by
    rw [List.length_map, hi5, hi50, List.drop_zero]; exact els.property))
  have hsv : sel.val = els.val.map (fun x => elemF (leafBytes_blanket ae) x.2) := by
    rw [hsel, hi5, hi50, List.drop_zero]
  simp only [hsel_eq, Std.bind_ok, Std.WP.spec_ok]
  exact ⟨_, _, _, rfl, hlv1, hsv, hq⟩

/-- On nonempty elements, `verify_multi_inclusion` accepts when `Proof::multi_inputs` returns
inputs on which `multi_root` over `FamilyNodes` returns a root that `eq` matches with `root`. -/
theorem verify_multi_inclusion.accepts (ret : Returns FI HI)
    {AE : core.convert.AsRef E (Slice Std.U8)} (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (proof : merkle.proof.Proof F D) (hasher : H)
    (els : Slice (merkle.location.Location F × E)) (root : D) (ne : els.length ≠ 0)
    (L : alloc.vec.Vec Std.U64) (X : alloc.vec.Vec (Slice Std.U8)) (Q : alloc.vec.Vec Std.U64)
    (r : D)
    (hmi : merkle.proof.Proof.multi_inputs FI HI.commonware_cryptographyDigestInst AE proof els =
      ok (some (L, X, Q)))
    (hmr : merkle.proof.multi.multi_root (NI FI HI)
      (merkle.proof.LeafBytes.Blanket
        (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)))
      HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst
      { hasher, family := () } proof.leaves.1 proof.inactive_peaks
      { locations := L.deref, elements := X.deref, positions := Q.deref,
        digests := proof.digests.deref } = ok (some r))
    (heq : HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
      r root = ok true) :
    merkle.proof.Proof.verify_multi_inclusion FI HI.commonware_cryptographyDigestInst HI AE proof
      hasher els root ⦃ b => b = true ⦄ := by
  unfold merkle.proof.Proof.verify_multi_inclusion
  obtain ⟨b, hb, hbv⟩ := spec_exists (core.slice.Slice.is_empty_spec els)
  have hbf : b = false := by
    cases b
    · rfl
    · exact absurd (by simpa using hbv) ne
  have hd : merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref FI proof.leaves =
      ok proof.leaves.1 := rfl
  rw [hb, hbf]
  simp only [Std.bind_ok, Bool.false_eq_true, ite_false, hmi, nodes_new_eq, hd]
  simp only [uncurry, hmr, Std.bind_ok]
  simp [core.option.Option.is_some_and,
    merkle.proof.Proof.verify_multi_inclusion.closure.Insts.CoreOpsFunctionFnOnceTupleDBool,
    merkle.proof.Proof.verify_multi_inclusion.closure.Insts.CoreOpsFunctionFnOnceTupleDBool.call_once,
    heq]

end commonware_storage.merkle.formal.surface
