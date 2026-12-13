module

public import CommonwareMerkle.Gen.Pipeline

/-! # The public surface the claims call

What the claims `verify_range_binding` and `verify_multi_binding` of
`storage/src/merkle/formal/claims.rs` use of the public Merkle surface (`Location::as_u64`,
`FamilyNodes`, `multi_proof_positions`, `Proof::verify_range_inclusion` and
`Proof::verify_multi_inclusion`), restated from the proofs specific to the extraction pipeline
that `Gen/Pipeline.lean` imports, and the spec of the harness `multi_inputs` of
`storage/src/merkle/formal/environment/harness.rs`. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.surface
open commonware_storage.merkle.proof

local notation "NI" => merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes

variable {F H D E : Type _} {FI : merkle.Family F}

/-! ## The public surface -/

/-- `Location::as_u64` returns the location's value. -/
theorem location_as_u64_eq (l : merkle.location.Location F) :
    merkle.location.Location.as_u64 FI l = ok l.1 :=
  pipeline.location_as_u64_eq l

/-- `FamilyNodes::new` wraps the hasher. -/
theorem nodes_new_eq (HI : merkle.hasher.Hasher H F D) (hasher : H) :
    merkle.proof.FamilyNodes.new FI HI hasher = ok { hasher, family := () } :=
  pipeline.nodes_new_eq HI hasher

/-- The digests of `FamilyNodes` over a hasher whose functions return are lawful. -/
theorem lawful {HI : merkle.hasher.Hasher H F D} {AD : core.convert.AsRef D (Slice Std.U8)}
    (ret : pipeline.Returns FI HI) (ad : ∀ d, ∃ s, AD.as_ref d = ok s) (hasher : H) :
    Lawful (NI FI HI) AD ({ hasher, family := () } : merkle.proof.FamilyNodes F H D) :=
  pipeline.lawful ret ad hasher

/-- `multi_proof_positions` returns what `Family::multi_proof_positions` does. -/
@[step] theorem multi_proof_positions.spec
    (mpp : ∀ l s, ∃ v, FI.multi_proof_positions l s = ok v) (leaves : merkle.location.Location F)
    (locs : Slice (merkle.location.Location F)) :
    merkle.proof.multi_proof_positions FI leaves locs ⦃ r => match r with
      | .Ok ps => FI.multi_proof_positions leaves locs = ok (some ps)
      | .Err _ => FI.multi_proof_positions leaves locs = ok none ⦄ :=
  pipeline.multi_proof_positions.spec mpp leaves locs

/-- On a nonempty range, `verify_range_inclusion` returns, and accepts only if `range_root`
over `FamilyNodes` returns a root that `eq` matches with `root`. -/
theorem verify_range_inclusion.spec {HI : merkle.hasher.Hasher H F D} {DI : merkle.Digest D}
    {PE : core.cmp.PartialEq D D} {AD : core.convert.AsRef D (Slice Std.U8)}
    {AE : core.convert.AsRef E (Slice Std.U8)} (ret : pipeline.Returns FI HI)
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (pe : ∀ a b, ∃ v, PE.eq a b = ok v)
    (ad : ∀ d, ∃ s, AD.as_ref d = ok s) (proof : merkle.proof.Proof F D) (hasher : H)
    (start : merkle.location.Location F) (elements : Slice E) (root : D)
    (ne : elements.length ≠ 0) :
    merkle.proof.Proof.verify_range_inclusion FI DI HI PE AD AE proof hasher start elements
      root ⦃ b => b = true → ∃ r,
        merkle.proof.range.range_root (NI FI HI) AE { hasher, family := () } proof.leaves.1
          proof.inactive_peaks start.1 (UScalar.cast .U64 elements.len) elements
          proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧ PE.eq root r = ok true ⦄ :=
  pipeline.verify_range_inclusion.spec ret ae pe ad proof hasher start elements root ne

/-- On nonempty elements, `verify_multi_inclusion` returns, and accepts only if
`Family::multi_proof_positions` returns one position per digest and `multi_root` over
`FamilyNodes`, on the values of the locations, clones of the elements and the values of those
positions, returns a root that `eq` matches with `root`. -/
theorem verify_multi_inclusion.spec {HI : merkle.hasher.Hasher H F D} {DI : merkle.Digest D}
    {PE : core.cmp.PartialEq D D} {AD : core.convert.AsRef D (Slice Std.U8)}
    {AE : core.convert.AsRef E (Slice Std.U8)} {CE : core.clone.Clone E}
    (ret : pipeline.Returns FI HI) (ae : ∀ e, ∃ s, AE.as_ref e = ok s)
    (pe : ∀ a b, ∃ v, PE.eq a b = ok v) (ad : ∀ d, ∃ s, AD.as_ref d = ok s)
    (ce : ∀ e, ∃ v, CE.clone e = ok v) (proof : merkle.proof.Proof F D) (hasher : H)
    (els : Slice (merkle.location.Location F × E)) (root : D) (ne : els.length ≠ 0) :
    merkle.proof.Proof.verify_multi_inclusion FI DI HI PE AD AE CE proof hasher els root ⦃ b =>
      b = true → ∃ (Ls : alloc.vec.Vec (merkle.location.Location F))
        (ps : alloc.vec.Vec (merkle.position.Position F)) (L Q : alloc.vec.Vec Std.U64)
        (X : alloc.vec.Vec E) (r : D),
        Ls.val = els.val.map Prod.fst ∧
        FI.multi_proof_positions proof.leaves Ls.deref = ok (some ps) ∧
        ps.val.length = proof.digests.val.length ∧
        L.val = Ls.val.map Prod.fst ∧
        X.val = els.val.map (fun x => cloneF ce x.2) ∧
        Q.val = ps.val.map Prod.fst ∧
        merkle.proof.multi.multi_root (NI FI HI) AE AD { hasher, family := () } proof.leaves.1
          proof.inactive_peaks
            { locations := L.deref, elements := X.deref, positions := Q.deref,
              digests := proof.digests.deref } = ok (some r) ∧
        PE.eq r root = ok true ⦄ :=
  pipeline.verify_multi_inclusion.spec ret ae pe ad ce proof hasher els root ne

/-! ## The harness -/

/-- `harness::locations` appends the locations of the elements from `i` on. -/
@[step] theorem locations.spec (els : Slice (merkle.location.Location F × E)) (i : Std.Usize)
    (list : alloc.vec.Vec (merkle.location.Location F)) (h : list.val.length ≤ i.val) :
    environment.harness.locations FI els i list ⦃ r =>
      r.val = list.val ++ (els.val.drop i.val).map Prod.fst ⦄ := by
  unfold environment.harness.locations
  step*
  · simp [List.drop_eq_nil_of_le (show els.val.length ≤ i.val by scalar_tac)]
  · simp [*]
  · rw [r_post, list1_post, i2_post, List.drop_eq_getElem_cons
      (show i.val < els.val.length by scalar_tac), ← l_post]
    simp
termination_by els.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `harness::location_values` appends the values of the locations from `i` on. -/
@[step] theorem location_values.spec (locs : Slice (merkle.location.Location F)) (i : Std.Usize)
    (list : alloc.vec.Vec Std.U64) (h : list.val.length ≤ i.val) :
    environment.harness.location_values FI locs i list ⦃ r =>
      r.val = list.val ++ (locs.val.drop i.val).map Prod.fst ⦄ := by
  unfold environment.harness.location_values
  step*
  · simp [List.drop_eq_nil_of_le (show locs.val.length ≤ i.val by scalar_tac)]; rfl
  · simp [*]
  · rw [r_post, list1_post, i3_post, List.drop_eq_getElem_cons
      (show i.val < locs.val.length by scalar_tac), ← l_post, i2_post]
    simp; rfl
termination_by locs.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `harness::position_values` appends the values of the positions from `i` on. -/
@[step] theorem position_values.spec (ps : Slice (merkle.position.Position F)) (i : Std.Usize)
    (list : alloc.vec.Vec Std.U64) (h : list.val.length ≤ i.val) :
    environment.harness.position_values FI ps i list ⦃ r =>
      r.val = list.val ++ (ps.val.drop i.val).map Prod.fst ⦄ := by
  unfold environment.harness.position_values
  step*
  · simp [List.drop_eq_nil_of_le (show ps.val.length ≤ i.val by scalar_tac)]; rfl
  · simp [*]
  · rw [r_post, list1_post, i3_post, List.drop_eq_getElem_cons
      (show i.val < ps.val.length by scalar_tac), ← p_post, i2_post]
    simp; rfl
termination_by ps.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `harness::copies` appends clones of the elements from `i` on. -/
@[step] theorem copies.spec {CE : core.clone.Clone E} (ce : ∀ e, ∃ v, CE.clone e = ok v)
    (els : Slice (merkle.location.Location F × E)) (i : Std.Usize)
    (list : alloc.vec.Vec E) (h : list.val.length ≤ i.val) :
    environment.harness.copies FI CE els i list ⦃ r =>
      r.val = list.val ++ (els.val.drop i.val).map (fun x => cloneF ce x.2) ⦄ := by
  unfold environment.harness.copies
  step*
  · simp [List.drop_eq_nil_of_le (show els.val.length ≤ i.val by scalar_tac)]
  · simp [*]
  · rw [r_post, list1_post, i2_post, List.drop_eq_getElem_cons
      (show i.val < els.val.length by scalar_tac), ← __post, t1_post]
    simp
termination_by els.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `multi_inputs` returns, and when `Family::multi_proof_positions` returns positions for
the locations of the elements, it returns the values of those locations, clones of the elements
and the values of those positions. -/
theorem multi_inputs.spec {CE : core.clone.Clone E}
    (mpp : ∀ l s, ∃ v, FI.multi_proof_positions l s = ok v) (ce : ∀ e, ∃ v, CE.clone e = ok v)
    (leaves : merkle.location.Location F) (els : Slice (merkle.location.Location F × E)) :
    environment.harness.multi_inputs FI CE leaves els ⦃ o =>
      ∀ (Ls : alloc.vec.Vec (merkle.location.Location F))
        (ps : alloc.vec.Vec (merkle.position.Position F)),
        Ls.val = els.val.map Prod.fst →
        FI.multi_proof_positions leaves Ls.deref = ok (some ps) →
        ∃ L X Q, o = some (L, X, Q) ∧ L.val = Ls.val.map Prod.fst ∧
          X.val = els.val.map (fun x => cloneF ce x.2) ∧ Q.val = ps.val.map Prod.fst ⦄ := by
  unfold environment.harness.multi_inputs
  step*
  all_goals
    intro Ls ps hLs hps
    have hsel : Ls = selected := by
      apply alloc.vec.Vec.ext
      rw [hLs, selected_post]
      simp
    subst_vars
    rw [hps] at r_post
  · obtain rfl : positions = ps := by simpa using r_post.symm
    refine ⟨v, v1, v2, rfl, ?_, ?_, ?_⟩
    · simpa [deref_val] using v_post
    · simpa using v1_post
    · simpa [deref_val] using v2_post
  · simp at r_post

end commonware_storage.merkle.formal.surface
