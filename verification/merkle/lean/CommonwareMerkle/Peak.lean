module

public import CommonwareMerkle.Gen.Funs
public import CommonwareVerification.Slice

/-! # What the extracted functions compute

Specs of the extracted Rust: `reconstruct` of `extract/single.rs` computes `reconN`, and the
honest digest of a subtree is `treeN`.
Everything here is checked; nothing is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

/-- The operations of `nodes` and `as_ref` on digests return. The proofs work from this; the
hypotheses of `claim%` are its fields, in this order (`Holds.lean`). -/
structure Lawful (H : element.Nodes N D) (A : core.convert.AsRef D (Slice Std.U8)) (nodes : N) :
    Prop where
  /-- `children` returns. -/
  children_ok : ∀ p h, ∃ c, H.children nodes p h = ok c
  /-- `leaf_digest` returns. -/
  leaf_ok : ∀ p e, ∃ d, H.leaf_digest nodes p e = ok d
  /-- `node_digest` returns. -/
  node_ok : ∀ p a b, ∃ d, H.node_digest nodes p a b = ok d
  /-- `fold` returns. -/
  fold_ok : ∀ a b, ∃ d, H.fold nodes a b = ok d
  /-- `commit` returns. -/
  commit_ok : ∀ n i f, ∃ d, H.commit nodes n i f = ok d
  /-- `backward` returns. -/
  backward_ok : ∃ o, H.backward nodes = ok o
  /-- `peaks` returns. -/
  peaks_ok : ∀ n, ∃ o, H.peaks nodes n = ok o
  /-- `as_ref` returns. -/
  as_ref_ok : ∀ d, ∃ s, A.as_ref d = ok s

/-! ## The lawful operations as pure functions -/

/-- `children` as a pure function. -/
noncomputable def childrenF (law : Lawful H A nodes) (p : Std.U64) (h : Std.U32) :
    Std.U64 × Std.U64 :=
  Classical.choose (law.children_ok p h)

/-- `leaf_digest` as a pure function. -/
noncomputable def leafF (law : Lawful H A nodes) (p : Std.U64) (e : Slice Std.U8) : D :=
  Classical.choose (law.leaf_ok p e)

/-- `node_digest` as a pure function. -/
noncomputable def nodeF (law : Lawful H A nodes) (p : Std.U64) (a b : D) : D :=
  Classical.choose (law.node_ok p a b)

/-- `fold` as a pure function. -/
noncomputable def foldF (law : Lawful H A nodes) (a b : D) : D :=
  Classical.choose (law.fold_ok a b)

/-- `commit` as a pure function. -/
noncomputable def commitF (law : Lawful H A nodes) (n : Std.U64) (i : Std.Usize) (f : D) : D :=
  Classical.choose (law.commit_ok n i f)

/-- `backward` as a pure value. -/
noncomputable def backwardF (law : Lawful H A nodes) : Bool :=
  Classical.choose law.backward_ok

/-- The bytes of a digest, as `as_ref` returns them. -/
noncomputable def viewF (law : Lawful H A nodes) (d : D) : Slice Std.U8 :=
  Classical.choose (law.as_ref_ok d)

theorem view_eq (law : Lawful H A nodes) (d : D) : A.as_ref d = ok (viewF law d) :=
  Classical.choose_spec (law.as_ref_ok d)

theorem children_eq (law : Lawful H A nodes) (p : Std.U64) (h : Std.U32) :
    H.children nodes p h = ok (childrenF law p h) :=
  Classical.choose_spec (law.children_ok p h)

theorem leaf_eq (law : Lawful H A nodes) (p : Std.U64) (e : Slice Std.U8) :
    H.leaf_digest nodes p e = ok (leafF law p e) :=
  Classical.choose_spec (law.leaf_ok p e)

theorem node_eq (law : Lawful H A nodes) (p : Std.U64) (a b : D) :
    H.node_digest nodes p a b = ok (nodeF law p a b) :=
  Classical.choose_spec (law.node_ok p a b)

/-- `1 << h` is `2 ^ h` below 64. -/
theorem one_shl_eq (h : Std.U32) (bound : h.val < 64) :
    ∃ z : Std.U64, (1#u64 <<< h) = ok z ∧ z.val = 2 ^ h.val := by
  have := Std.U64.ShiftLeft_spec 1#u64 h (by simpa using bound)
  cases e : (1#u64 <<< h) with
  | ret z =>
    rw [e] at this
    refine ⟨z, rfl, ?_⟩
    simp only [Std.WP.spec_ok] at this
    rw [this.1]
    have : 2 ^ h.val < Std.U64.size := by
      have : 2 ^ h.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) bound
      simpa [Std.U64.size, Std.U64.numBits] using this
    simp [Nat.one_shiftLeft, Nat.mod_eq_of_lt this]
  | _ => rw [e] at this; simp at this

section Specs

variable (law : Lawful H A nodes)
include law

@[step] theorem fold.spec (a b : D) : H.fold nodes a b ⦃ d => d = foldF law a b ⦄ := by
  rw [Classical.choose_spec (law.fold_ok a b)]; simp [foldF]

@[step] theorem commit.spec (n : Std.U64) (i : Std.Usize) (f : D) :
    H.commit nodes n i f ⦃ d => d = commitF law n i f ⦄ := by
  rw [Classical.choose_spec (law.commit_ok n i f)]; simp [commitF]

@[step] theorem backward.spec : H.backward nodes ⦃ o => o = backwardF law ⦄ := by
  rw [Classical.choose_spec law.backward_ok]; simp [backwardF]

@[step] theorem children.spec (p : Std.U64) (h : Std.U32) :
    H.children nodes p h ⦃ c => c = childrenF law p h ⦄ := by
  rw [children_eq law]; simp

@[step] theorem leaf.spec (p : Std.U64) (e : Slice Std.U8) :
    H.leaf_digest nodes p e ⦃ d => d = leafF law p e ⦄ := by
  rw [leaf_eq law]; simp

@[step] theorem node.spec (p : Std.U64) (a b : D) :
    H.node_digest nodes p a b ⦃ d => d = nodeF law p a b ⦄ := by
  rw [node_eq law]; simp

omit law in
/-- `2 ^ (h - 1) + 2 ^ (h - 1) = 2 ^ h` for a positive `h`. -/
theorem pow_halves {h i : Nat} (pos : 1 ≤ h) (pred : i = h - 1) : 2 ^ h = 2 ^ i + 2 ^ i := by
  subst pred
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp [Nat.pow_succ]; omega

omit law in
/-- A `u64` below a slice's length casts to the same `usize`. -/
theorem cast_usize_val {α : Type _} (s : Slice α) (x : Std.U64) (lt : x.val < s.length) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := s.property
  simp only [Usize.max_def] at this
  have : 0 < 2 ^ Usize.numBits := Nat.two_pow_pos _
  have : UScalarTy.Usize.numBits = Usize.numBits := by simp [Usize.numBits_def]
  simp only [this]
  simp at lt
  omega

omit law in
/-- A slice's length fits in a `u64`. -/
theorem slice_length_le_u64 {α : Type _} (s : Slice α) : s.length ≤ U64.max := by
  have := s.property
  simp only [Usize.max_def] at this
  have : Usize.numBits ≤ 64 := by simp [Usize.numBits_def]
  have : 2 ^ Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) this
  have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  simp at this ⊢
  omega

omit law in
/-- A slice's length casts to the same `u64`. -/
theorem cast_len_u64 {α : Type _} (s : Slice α) :
    (UScalar.cast UScalarTy.U64 s.len).val = s.length := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := slice_length_le_u64 s
  have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  simp at *
  omega

omit law in
@[step] theorem one_shl.spec (h : Std.U32) (bound : h.val < 64) :
    (1#u64 <<< h) ⦃ z => z.val = 2 ^ h.val ⦄ := by
  obtain ⟨z, e, v⟩ := one_shl_eq h bound
  rw [e]; simpa using v

/-! ## Pure models of the honest digest and `environment.extract.single.reconstruct` -/

/-- `children` at a height given as a natural number. -/
noncomputable def childrenN (p : Std.U64) (n : Nat) : Std.U64 × Std.U64 :=
  if h : n < 2 ^ 32 then childrenF law p (UScalar.ofNatCore n (by simpa using h)) else (p, p)

theorem childrenN_eq (p : Std.U64) (h : Std.U32) : childrenN law p h.val = childrenF law p h := by
  unfold childrenN
  rw [dite_eq_left_of_eq_true (eq_true (by scalar_tac))]
  congr

/-- The honest digest of the subtree at `p` with `2 ^ n` leaves, the first at index `f`, when
the leaf at each index `i` holds `el i`. -/
noncomputable def treeN (el : Nat → Slice Std.U8) : Std.U64 → Nat → Nat → D
  | p, 0, f => leafF law p (el f)
  | p, n + 1, f =>
    nodeF law p (treeN el (childrenN law p (n + 1)).1 n f)
      (treeN el (childrenN law p (n + 1)).2 n (f + 2 ^ n))

/-- What `environment.extract.single.reconstruct` computes, with the cursor as a natural number. -/
noncomputable def reconN (e : Slice Std.U8) (s : List D) :
    Std.U64 → Nat → Nat → Nat → Option (D × Nat)
  | p, 0, _, c => some (leafF law p e, c)
  | p, n + 1, o, c =>
    if o < 2 ^ n then
      match reconN e s (childrenN law p (n + 1)).1 n o c with
      | none => none
      | some (d, c1) => if h : c1 < s.length then some (nodeF law p d s[c1], c1 + 1) else none
    else if h : c < s.length then
      match reconN e s (childrenN law p (n + 1)).2 n (o - 2 ^ n) (c + 1) with
      | none => none
      | some (d, c1) => some (nodeF law p s[c] d, c1)
    else none

/-! ## The extracted functions compute their models -/

/-- `environment.extract.single.reconstruct` computes `reconN`, on every input. -/
@[step] theorem reconstruct.spec (p : Std.U64) (height : Std.U32) (offset : Std.U64)
    (e : Slice Std.U8) (s : Slice D) (cursor : Std.Usize) (bound : height.val < 64)
    (offb : offset.val < 2 ^ height.val) :
    environment.extract.single.reconstruct H nodes p height offset e s cursor ⦃ r =>
      r.map (fun x => (x.1, x.2.val)) = reconN law e s.val p height.val offset.val cursor.val ⦄ := by
  unfold environment.extract.single.reconstruct
  step*
  all_goals first
    | (have := pow_halves ‹1 ≤ _› ‹_ = _ - 1›; scalar_tac)
    | skip
  all_goals try rcases result with ⟨d, c1⟩
  all_goals try step*
  · simp [reconN, t_post]
  all_goals
    have hh : height.val = i.val + 1 := by omega
    have hc : childrenN law p (i.val + 1) = (left, right) := by
      rw [← hh, childrenN_eq, left_post]
    clear i_post
    rw [hh, reconN, hc]
    simp only
    first
      | rw [if_pos (by rw [← half_post]; assumption)]
      | rw [if_neg (by rw [← half_post]; assumption)]
    subst_vars
    try simp only [Option.map_some, Option.map_none, i2_post, i3_post, half_post] at o_post
    try replace o_post := o_post.symm
    simp_all
  all_goals scalar_tac
termination_by height.val
decreasing_by all_goals scalar_decr_tac

omit law in
/-- `bytes_eq` accepts equal slices. -/
theorem bytes_eq_refl (a : Slice Std.U8) : bytes_eq a a ⦃ r => r = true ⦄ := by
  unfold bytes_eq
  simp [CommonwareVerification.slice_eq_u8_ok]

end Specs

end commonware_storage.merkle.formal
