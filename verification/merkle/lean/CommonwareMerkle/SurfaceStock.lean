module

public import CommonwareMerkle.Clone
public import CommonwareMerkle.RangeClaim
public import CommonwareMerkle.MultiRebuild

/-! # The public surface of the stock pipeline

Specs of `storage/src/merkle/formal/surface/trusted.rs`, the copy of production's public Merkle
surface that the stock extraction mounts as `crate::merkle`: `FamilyNodes`, and
`Proof::verify_range_inclusion` and `Proof::verify_multi_inclusion`, for implementations of
`Family` and `Hasher` whose functions return (`Returns`). `Surface.lean` restates them for
the claim proofs. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.pipeline
open commonware_storage.merkle.proof

local notation "NI" => merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes

variable {F H D E : Type _}

/-- The functions of the implementations `FI` of `Family` and `HI` of `Hasher` return: the
hypotheses `claim%` grants for them, in its order. -/
structure Returns (FI : merkle.Family F) (HI : merkle.hasher.Hasher H F D) : Prop where
  max_leaves : ∃ v, FI.MAX_LEAVES = ok v
  location_to_position : ∀ l, ∃ v, FI.location_to_position l = ok v
  peaks : ∀ p, ∃ v, FI.peaks p = ok v
  children : ∀ p h, ∃ v, FI.children p h = ok v
  multi_proof_positions : ∀ l s, ∃ v, FI.multi_proof_positions l s = ok v
  root_bagging : ∀ h, ∃ v, HI.root_bagging h = ok v
  node_digest : ∀ h p a b, ∃ v, HI.node_digest h p a b = ok v
  leaf_digest : ∀ h p e, ∃ v, HI.leaf_digest h p e = ok v
  fold : ∀ h a b, ∃ v, HI.fold h a b = ok v
  root : ∀ h l i s, ∃ v, HI.root h l i s = ok v
  root_from_folded_peaks : ∀ h l i f, ∃ v, HI.root_from_folded_peaks h l i f = ok v

variable {FI : merkle.Family F}

theorem location_as_u64_eq (l : merkle.location.Location F) :
    merkle.location.Location.as_u64 FI l = ok l.1 := by
  obtain ⟨i, u⟩ := l; rfl

theorem position_as_u64_eq (p : merkle.position.Position F) :
    merkle.position.Position.as_u64 FI p = ok p.1 := by
  obtain ⟨i, u⟩ := p; rfl

@[step] theorem location_as_u64.spec (l : merkle.location.Location F) :
    merkle.location.Location.as_u64 FI l ⦃ x => x = l.1 ⦄ := by
  rw [location_as_u64_eq]; simp

@[step] theorem position_as_u64.spec (p : merkle.position.Position F) :
    merkle.position.Position.as_u64 FI p ⦃ x => x = p.1 ⦄ := by
  rw [position_as_u64_eq]; simp

theorem nodes_new_eq (HI : merkle.hasher.Hasher H F D) (hasher : H) :
    merkle.proof.FamilyNodes.new FI HI hasher = ok { hasher, family := () } := rfl

@[step] theorem nodes_new.spec (HI : merkle.hasher.Hasher H F D) (hasher : H) :
    merkle.proof.FamilyNodes.new FI HI hasher ⦃ x => x = { hasher, family := () } ⦄ := by
  rw [nodes_new_eq]; simp

/-- `multi_proof_positions` returns what `Family::multi_proof_positions` does. -/
@[step] theorem multi_proof_positions.spec
    (mpp : ∀ l s, ∃ v, FI.multi_proof_positions l s = ok v) (leaves : merkle.location.Location F)
    (locs : Slice (merkle.location.Location F)) :
    merkle.proof.multi_proof_positions FI leaves locs ⦃ r => match r with
      | .Ok ps => FI.multi_proof_positions leaves locs = ok (some ps)
      | .Err _ => FI.multi_proof_positions leaves locs = ok none ⦄ := by
  obtain ⟨o, ho⟩ := mpp leaves locs
  unfold merkle.proof.multi_proof_positions
  rw [ho]
  cases o <;> simp

/-- `list_peaks` returns. -/
@[step] theorem list_peaks.spec (all : Slice (merkle.position.Position F × Std.U32))
    (i : Std.Usize) (start : Std.U64) (list : alloc.vec.Vec element.Peak)
    (h : list.val.length ≤ i.val) :
    merkle.proof.list_peaks FI all i start list ⦃ _ => True ⦄ := by
  unfold merkle.proof.list_peaks
  step*
  obtain ⟨pos, height⟩ := p
  step*
  simp [*]
termination_by all.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `locations_of` appends the locations of the elements from `i` on. -/
@[step] theorem locations_of.spec (els : Slice (merkle.location.Location F × E)) (i : Std.Usize)
    (list : alloc.vec.Vec (merkle.location.Location F)) (h : list.val.length ≤ i.val) :
    merkle.proof.locations_of FI els i list ⦃ r =>
      r.val = list.val ++ (els.val.drop i.val).map Prod.fst ⦄ := by
  unfold merkle.proof.locations_of
  step*
  · simp [List.drop_eq_nil_of_le (show els.val.length ≤ i.val by scalar_tac)]
  · simp [*]
  · rw [r_post, list1_post, i2_post, List.drop_eq_getElem_cons
      (show i.val < els.val.length by scalar_tac), ← l_post]
    simp
termination_by els.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `location_values` appends the values of the locations from `i` on. -/
@[step] theorem location_values.spec (locs : Slice (merkle.location.Location F)) (i : Std.Usize)
    (list : alloc.vec.Vec Std.U64) (h : list.val.length ≤ i.val) :
    merkle.proof.location_values FI locs i list ⦃ r =>
      r.val = list.val ++ (locs.val.drop i.val).map Prod.fst ⦄ := by
  unfold merkle.proof.location_values
  step*
  · simp [List.drop_eq_nil_of_le (show locs.val.length ≤ i.val by scalar_tac)]; rfl
  · simp [*]
  · rw [r_post, list1_post, i3_post, List.drop_eq_getElem_cons
      (show i.val < locs.val.length by scalar_tac), ← l_post, i2_post]
    simp; rfl
termination_by locs.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `position_values` appends the values of the positions from `i` on. -/
@[step] theorem position_values.spec (ps : Slice (merkle.position.Position F)) (i : Std.Usize)
    (list : alloc.vec.Vec Std.U64) (h : list.val.length ≤ i.val) :
    merkle.proof.position_values FI ps i list ⦃ r =>
      r.val = list.val ++ (ps.val.drop i.val).map Prod.fst ⦄ := by
  unfold merkle.proof.position_values
  step*
  · simp [List.drop_eq_nil_of_le (show ps.val.length ≤ i.val by scalar_tac)]; rfl
  · simp [*]
  · rw [r_post, list1_post, i3_post, List.drop_eq_getElem_cons
      (show i.val < ps.val.length by scalar_tac), ← p_post, i2_post]
    simp; rfl
termination_by ps.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `elements_of` appends clones of the elements from `i` on. -/
@[step] theorem elements_of.spec {CE : core.clone.Clone E} (ce : ∀ e, ∃ v, CE.clone e = ok v)
    (els : Slice (merkle.location.Location F × E)) (i : Std.Usize)
    (list : alloc.vec.Vec E) (h : list.val.length ≤ i.val) :
    merkle.proof.elements_of FI CE els i list ⦃ r =>
      r.val = list.val ++ (els.val.drop i.val).map (fun x => cloneF ce x.2) ⦄ := by
  unfold merkle.proof.elements_of
  step*
  · simp [List.drop_eq_nil_of_le (show els.val.length ≤ i.val by scalar_tac)]
  · simp [*]
  · rw [r_post, list1_post, i2_post, List.drop_eq_getElem_cons
      (show i.val < els.val.length by scalar_tac), ← __post, t1_post]
    simp
termination_by els.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- The digests of `FamilyNodes` over a hasher whose functions return are lawful. -/
theorem lawful {HI : merkle.hasher.Hasher H F D} {AD : core.convert.AsRef D (Slice Std.U8)}
    (ret : Returns FI HI) (ad : ∀ d, ∃ s, AD.as_ref d = ok s) (hasher : H) :
    Lawful (NI FI HI) AD ({ hasher, family := () } : merkle.proof.FamilyNodes F H D) where
  children_ok p h := by
    obtain ⟨⟨⟨l, _⟩, ⟨r, _⟩⟩, hv⟩ := ret.children (p, ()) h
    exact ⟨(l, r), by
      simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.children,
        merkle.position.Position.new, merkle.position.Position.as_u64, merkle.position.Position,
        Std.bind_ok, hv]
      simp⟩
  leaf_ok p e := by
    obtain ⟨v, hv⟩ := ret.leaf_digest hasher (p, ()) e
    exact ⟨v, by
      simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.leaf_digest,
        merkle.position.Position.new, merkle.position.Position, Std.bind_ok, hv]⟩
  node_ok p a b := by
    obtain ⟨v, hv⟩ := ret.node_digest hasher (p, ()) a b
    exact ⟨v, by
      simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.node_digest,
        merkle.position.Position.new, merkle.position.Position, Std.bind_ok, hv]⟩
  fold_ok a b := by
    obtain ⟨v, hv⟩ := ret.fold hasher a b
    exact ⟨v, by
      simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.fold, hv]⟩
  commit_ok n i f := by
    obtain ⟨v, hv⟩ := ret.root_from_folded_peaks hasher (n, ()) i f
    exact ⟨v, by
      simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.commit,
        merkle.location.Location.new, merkle.location.Location, Std.bind_ok, hv]⟩
  backward_ok := by
    obtain ⟨v, hv⟩ := ret.root_bagging hasher
    simp [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.backward,
      hv, merkle.Bagging.Insts.CoreCmpPartialEqBagging.eq]
  peaks_ok n := by
    obtain ⟨⟨m, _⟩, hm⟩ := ret.max_leaves
    simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks,
      merkle.location.Location.new, merkle.location.Location.is_valid,
      merkle.location.Location.as_u64, merkle.location.Location, hm, Std.bind_ok]
    simp
    split
    · obtain ⟨p, hp⟩ := ret.location_to_position (n, ())
      obtain ⟨all, ha⟩ := ret.peaks p
      simp only [hp, ha, Std.bind_ok]
      obtain ⟨o, ho, -⟩ := spec_exists (list_peaks.spec (FI := FI) all.deref 0#usize 0#u64
        (alloc.vec.Vec.new element.Peak) (by simp))
      exact ⟨o, ho⟩
    · exact ⟨_, rfl⟩
  as_ref_ok := ad

/-- On a nonempty range, `verify_range_inclusion` returns, and accepts only if `range_root`
over `FamilyNodes` returns a root that `eq` matches with `root`. -/
theorem verify_range_inclusion.spec {HI : merkle.hasher.Hasher H F D} {DI : merkle.Digest D}
    {PE : core.cmp.PartialEq D D} {AD : core.convert.AsRef D (Slice Std.U8)}
    {AE : core.convert.AsRef E (Slice Std.U8)} (ret : Returns FI HI)
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (pe : ∀ a b, ∃ v, PE.eq a b = ok v)
    (ad : ∀ d, ∃ s, AD.as_ref d = ok s) (proof : merkle.proof.Proof F D) (hasher : H)
    (start : merkle.location.Location F) (elements : Slice E) (root : D)
    (ne : elements.length ≠ 0) :
    merkle.proof.Proof.verify_range_inclusion FI DI HI PE AD AE proof hasher start elements
      root ⦃ b => b = true → ∃ r,
        merkle.proof.range.range_root (NI FI HI) AE { hasher, family := () } proof.leaves.1
          proof.inactive_peaks start.1 (UScalar.cast .U64 elements.len) elements
          proof.digests.deref false (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧ PE.eq root r = ok true ⦄ := by
  have law := lawful ret ad hasher
  obtain ⟨⟨n, _⟩, ip, ds⟩ := proof
  obtain ⟨s, _⟩ := start
  obtain ⟨⟨m, _⟩, hm⟩ := ret.max_leaves
  obtain ⟨x, hx, hxp⟩ := spec_exists (range_root_listed law ae n ip s
    (UScalar.cast .U64 elements.len) elements ds.deref)
  unfold merkle.proof.Proof.verify_range_inclusion merkle.proof.Proof.reconstruct_root
  simp only [merkle.location.Location.is_valid_index, merkle.location.Location.checked_add,
    merkle.location.Location.as_u64, merkle.location.Location.new, merkle.proof.FamilyNodes.new,
    merkle.location.Location, hm, Std.bind_ok, lift]
  simp
  have hne : ¬elements.len = 0#usize := fun h => ne (by
    have := congrArg UScalar.val h; simpa using this)
  obtain ⟨xr, xu⟩ := x
  obtain ⟨rfl, -⟩ := hxp
  rw [hx]
  simp only [hne, ite_false]
  cases xr with
  | Err e =>
    by_cases h1 : s.val < m.val
    · simp only [h1, decide_true, ↓reduceIte]
      cases s.checked_add (UScalar.cast UScalarTy.U64 elements.len) <;> simp
      split_ifs <;> simp
    · simp [h1]
  | Ok t =>
    obtain ⟨v, hv⟩ := pe root t
    by_cases h1 : s.val < m.val
    · simp only [h1, decide_true, ↓reduceIte]
      cases s.checked_add (UScalar.cast UScalarTy.U64 elements.len) <;> simp
      split_ifs <;> simp
      split_ifs <;> simp [hv]
    · simp [h1]

/-- On nonempty elements, `verify_multi_inclusion` returns, and accepts only if
`Family::multi_proof_positions` returns one position per digest and `multi_root` over
`FamilyNodes`, on the values of the locations, clones of the elements and the values of those
positions, returns a root that `eq` matches with `root`. -/
theorem verify_multi_inclusion.spec {HI : merkle.hasher.Hasher H F D} {DI : merkle.Digest D}
    {PE : core.cmp.PartialEq D D} {AD : core.convert.AsRef D (Slice Std.U8)}
    {AE : core.convert.AsRef E (Slice Std.U8)} {CE : core.clone.Clone E} (ret : Returns FI HI)
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (pe : ∀ a b, ∃ v, PE.eq a b = ok v)
    (ad : ∀ d, ∃ s, AD.as_ref d = ok s) (ce : ∀ e, ∃ v, CE.clone e = ok v)
    (proof : merkle.proof.Proof F D) (hasher : H)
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
        PE.eq r root = ok true ⦄ := by
  have law := lawful ret ad hasher
  unfold merkle.proof.Proof.verify_multi_inclusion
  have hne : ¬els.len = 0#usize := fun h => ne (by
    have := congrArg UScalar.val h; simpa using this)
  simp only [hne, ite_false]
  step with pipeline.locations_of.spec
  step with multi_proof_positions.spec ret.multi_proof_positions
  step*
  subst_vars
  obtain ⟨v, hv⟩ := pe reconstructed root
  rw [hv]
  simp only [Std.WP.spec_ok]
  intro hvt
  obtain ⟨o, ho, hpost⟩ := spec_exists (multi_root.spec law ae proof.leaves.1 proof.inactive_peaks
    { locations := locations1.deref, elements := selected.deref, positions := positions1.deref,
      digests := proof.digests.deref })
  refine ⟨locations, positions, locations1, positions1, selected, reconstructed, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hvt ▸ hv⟩
  · simpa using locations_post
  · simpa using r_post
  · simpa using ‹¬(positions.len != proof.digests.len) = true›
  · simpa [deref_val] using locations1_post
  · simpa using selected_post
  · simpa [deref_val] using positions1_post
  · rw [ho, hpost, o_post]

end commonware_storage.merkle.formal.pipeline
