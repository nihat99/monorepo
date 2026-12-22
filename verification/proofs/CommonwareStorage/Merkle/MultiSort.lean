module

public import CommonwareStorage.Merkle.MultiBase

/-! # Binary searches on sorted lists

On a strictly ascending list, `splitN` is the partition point of a bound and `findN` finds only
the value it is asked for. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model

/-- The list is strictly ascending. -/
def Sorted (l : List Std.U64) : Prop :=
  ∀ i j (hi : i < j) (hj : j < l.length), (l[i]'(by omega)).val < l[j].val

theorem sorted_of_asc (l : List Std.U64) (h : AscFrom l 0) : Sorted l := by
  have h0 := h
  have step : ∀ i d (h : i + d + 1 < l.length), (l[i]'(by omega)).val < (l[i + d + 1]'h).val := by
    intro i d
    induction d with
    | zero => intro h; exact h0 i h (by omega)
    | succ d ih =>
      intro h
      have a := ih (by omega)
      have b := h0 (i + d + 1) (by omega) (by omega)
      have e : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
      simp only [e]
      omega
  intro i j hij hj
  have e : j = i + (j - i - 1) + 1 := by omega
  have := step i (j - i - 1) (by omega)
  simp only [← e] at this
  exact this

theorem sorted_mono (l : List Std.U64) (s : Sorted l) {i j : Nat} (h : i ≤ j) (hj : j < l.length) :
    (l[i]'(by omega)).val ≤ (l[j]'hj).val := by
  by_cases e : i = j
  · subst e; exact Nat.le_refl _
  · exact Nat.le_of_lt (s i j (by omega) hj)

/-- `splitN` stays within `lo` and `hi`, on any list. -/
theorem splitN_bounds (l : List Std.U64) (lo hi b : Nat) (le : lo ≤ hi) :
    lo ≤ splitN l lo hi b ∧ splitN l lo hi b ≤ hi := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [splitN]
    split_ifs with h1 h2
    · have := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi (by omega) rfl
      omega
    · have := ih ((lo + (hi - lo) / 2) - lo) (by omega) lo (lo + (hi - lo) / 2) (by omega) rfl
      omega
    · omega

/-- On a sorted list, `splitN` is the partition point of `b` in `lo..hi`. -/
theorem splitN_part (l : List Std.U64) (s : Sorted l) (lo hi b : Nat) (le : lo ≤ hi)
    (hl : hi ≤ l.length) :
    (∀ i (h : i < l.length), lo ≤ i → i < splitN l lo hi b → l[i].val < b) ∧
      (∀ i (h : i < l.length), splitN l lo hi b ≤ i → i < hi → b ≤ l[i].val) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [splitN]
    by_cases h1 : lo < hi ∧ hi ≤ l.length
    · rw [dif_pos h1]
      have hm : lo + (hi - lo) / 2 < l.length := by omega
      by_cases h2 : (l[lo + (hi - lo) / 2]'hm).val < b
      · simp only [h2, if_true]
        obtain ⟨p1, p2⟩ := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi (by omega) hl rfl
        have bd := splitN_bounds l (lo + (hi - lo) / 2 + 1) hi b (by omega)
        refine ⟨fun i hi' hlo hs => ?_, fun i hi' hs hh => p2 i hi' hs hh⟩
        by_cases hc : i ≤ lo + (hi - lo) / 2
        · have := sorted_mono l s hc hm
          have e : (l[i]'hi').val ≤ (l[lo + (hi - lo) / 2]'hm).val := by
            exact sorted_mono l s hc hm
          omega
        · exact p1 i hi' (by omega) hs
      · simp only [h2, if_false]
        obtain ⟨p1, p2⟩ := ih ((lo + (hi - lo) / 2) - lo) (by omega) lo (lo + (hi - lo) / 2) (by omega) (by omega) rfl
        refine ⟨fun i hi' hlo hs => p1 i hi' hlo hs, fun i hi' hs hh => ?_⟩
        by_cases hc : i < lo + (hi - lo) / 2
        · exact p2 i hi' hs hc
        · have e : (l[lo + (hi - lo) / 2]'hm).val ≤ (l[i]'hi').val :=
            sorted_mono l s (by omega) hi'
          omega
    · rw [dif_neg h1]
      refine ⟨fun i hi' hlo hs => by omega, fun i hi' hs hh => by omega⟩

/-- On a sorted list, the partition point does not depend on where the search starts, as long as
it starts at or before it. -/
theorem splitN_from (l : List Std.U64) (s : Sorted l) (lo lo' hi b : Nat) (h1 : lo ≤ lo')
    (h2 : lo' ≤ splitN l lo hi b) (le : lo ≤ hi) (hl : hi ≤ l.length) :
    splitN l lo' hi b = splitN l lo hi b := by
  have bd := splitN_bounds l lo hi b le
  have bd' := splitN_bounds l lo' hi b (by omega)
  have P := splitN_part l s lo hi b le hl
  have P' := splitN_part l s lo' hi b (by omega) hl
  by_cases hc : splitN l lo' hi b < splitN l lo hi b
  · have a := P.1 (splitN l lo' hi b) (by omega) (by omega) hc
    have c := P'.2 (splitN l lo' hi b) (by omega) (Nat.le_refl _) (by omega)
    omega
  · by_cases hd : splitN l lo hi b < splitN l lo' hi b
    · have a := P'.1 (splitN l lo hi b) (by omega) h2 hd
      have c := P.2 (splitN l lo hi b) (by omega) (Nat.le_refl _) (by omega)
      omega
    · omega

/-- On a sorted list, an index lies before the partition point exactly when its entry lies
below the bound. -/
theorem splitN_index (l : List Std.U64) (s : Sorted l) (lo hi b k : Nat) (le : lo ≤ hi)
    (hl : hi ≤ l.length) (hk : lo ≤ k) (hkh : k < hi) :
    k < splitN l lo hi b ↔ (l[k]'(by omega)).val < b := by
  have P := splitN_part l s lo hi b le hl
  constructor
  · intro h; exact P.1 k (by omega) hk h
  · intro h
    by_contra hc
    have := P.2 k (by omega) (by omega) hkh
    omega

/-- `findN` returns only an index of the value. -/
theorem findN_some (l : List Std.U64) (v lo hi i : Nat) (h : findN l v lo hi = some i) :
    lo ≤ i ∧ i < hi ∧ ∃ hi' : i < l.length, (l[i]'hi').val = v := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi i with
  | _ n ih =>
    rw [findN] at h
    by_cases h1 : lo < hi ∧ hi ≤ l.length
    · rw [dif_pos h1] at h
      by_cases h2 : (l[lo + (hi - lo) / 2]'(by omega)).val = v
      · simp only [h2, if_true] at h
        have : lo + (hi - lo) / 2 = i := Option.some.inj h
        subst this
        exact ⟨by omega, by omega, by omega, h2⟩
      · simp only [h2, if_false] at h
        by_cases h3 : (l[lo + (hi - lo) / 2]'(by omega)).val < v
        · simp only [h3, if_true] at h
          have := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi i h rfl
          obtain ⟨a, b, c, d⟩ := this
          exact ⟨by omega, b, c, d⟩
        · simp only [h3, if_false] at h
          have := ih ((lo + (hi - lo) / 2) - lo) (by omega) lo (lo + (hi - lo) / 2) i h rfl
          obtain ⟨a, b, c, d⟩ := this
          exact ⟨a, by omega, c, d⟩
    · rw [dif_neg h1] at h
      exact absurd h (by simp)

/-- On a strictly ascending list, `findN` finds an index of the value it is asked for. -/
theorem findN_complete (l : List Std.U64) (s : Sorted l) (v lo hi i : Nat) (hlo : lo ≤ i)
    (hih : i < hi) (hl : hi ≤ l.length) (hv : (l[i]'(by omega)).val = v) :
    findN l v lo hi = some i := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [findN, dif_pos ⟨by omega, hl⟩]
    have hm : lo + (hi - lo) / 2 < l.length := by omega
    by_cases h2 : (l[lo + (hi - lo) / 2]'hm).val = v
    · simp only [h2, if_true]
      congr 1
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := s _ i h (by omega)
        omega
      · have := s i _ h hm
        omega
    · simp only [h2, if_false]
      by_cases h3 : (l[lo + (hi - lo) / 2]'hm).val < v
      · simp only [h3, if_true]
        have hgt : lo + (hi - lo) / 2 < i := by
          by_contra hc
          have := sorted_mono l s (show i ≤ lo + (hi - lo) / 2 by omega) hm
          omega
        exact ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi
          (by omega) hih hl hv rfl
      · simp only [h3, if_false]
        have hlt : i < lo + (hi - lo) / 2 := by
          by_contra hc
          have := sorted_mono l s (show lo + (hi - lo) / 2 ≤ i by omega) (by omega)
          omega
        exact ih ((lo + (hi - lo) / 2) - lo) (by omega) lo (lo + (hi - lo) / 2)
          hlo hlt (by omega) hv rfl


theorem subslice_lt {α : Type _} (l s : List α) (lo hi : Nat) (hsv : s = (l.drop lo).take (hi - lo))
    (k : Nat) (hk : k < s.length) : lo + k < l.length ∧ k < hi - lo := by
  subst hsv
  simp only [List.length_take, List.length_drop] at hk
  omega

theorem subslice_getElem {α : Type _} (l s : List α) (lo hi : Nat)
    (hsv : s = (l.drop lo).take (hi - lo)) (k : Nat) (hk : k < s.length) :
    s[k]'hk = l[lo + k]'(subslice_lt l s lo hi hsv k hk).1 := by
  have h := subslice_lt l s lo hi hsv k hk
  subst hsv
  simp only [List.getElem_take, List.getElem_drop]

/-- The prefix of a slice of a strictly ascending list that lies below a bound ends at `splitN`. -/
theorem takeWhile_len_splitN (l : List Std.U64) (sl : Sorted l) (lo hi bound : Nat) (le : lo ≤ hi)
    (hl : hi ≤ l.length) (s : List Std.U64) (hsv : s = (l.drop lo).take (hi - lo))
    (p : Std.U64 → Bool) (hp : ∀ x, p x = decide (x.val < bound)) :
    (s.takeWhile p).length = splitN l lo hi bound - lo := by
  have hlen : s.length = hi - lo := by
    rw [hsv]; simp only [List.length_take, List.length_drop]; omega
  have hget : ∀ k (hk : k < s.length), s[k]'hk = l[lo + k]'(by omega) := by
    intro k hk
    rw [subslice_getElem l s lo hi hsv k hk]
  have bd := splitN_bounds l lo hi bound le
  have P := splitN_part l sl lo hi bound le hl
  apply List.length_takeWhile_eq_of_getElem _ _ _ (by omega)
  · intro k hk hk'
    simp only [hp, hget, decide_eq_true_eq]
    exact P.1 (lo + k) (by omega) (by omega) (by omega)
  · intro k hk hk'
    simp only [hp, hget, decide_eq_false_iff_not, not_lt]
    exact P.2 (lo + k) (by omega) (by omega) (by omega)

/-- A strictly ascending list is partitioned by a bound. -/
theorem partition_part (l : List Std.U64) (sl : Sorted l) (lo hi : Nat) (s : List Std.U64)
    (hsv : s = (l.drop lo).take (hi - lo)) (bound : Std.U64) :
    ∀ (i j : Nat) (hi' : i < s.length) (hj : j < s.length), i < j →
      decide (s[j] < bound) = true → decide (s[i] < bound) = true := by
  intro i j hi' hj hij hp
  simp only [decide_eq_true_eq] at hp ⊢
  rw [subslice_getElem l s lo hi hsv i hi']
  rw [subslice_getElem l s lo hi hsv j hj] at hp
  have := sl (lo + i) (lo + j) (by omega) (subslice_lt l s lo hi hsv j hj).1
  scalar_tac

/-- The partition point of a bound in the locations from `lo` on is `splitN`. -/
theorem partition_split (l : List Std.U64) (sl : Sorted l) (lo : Nat) (hlo : lo ≤ l.length)
    (s : List Std.U64) (hsv : s = (l.drop lo).take (l.length - lo)) (bound : Std.U64) (i : Nat)
    (hi : i = (s.takeWhile (fun x => decide (x < bound))).length) :
    lo + i = splitN l lo l.length bound.val := by
  have := takeWhile_len_splitN l sl lo l.length bound.val hlo (le_refl _) s hsv
    (fun x => decide (x < bound)) (by
      intro x; apply decide_eq_decide.mpr; constructor <;> intro h <;> scalar_tac)
  have bd := splitN_bounds l lo l.length bound.val hlo
  omega

/-- The partition point of a bound in the locations of `lo..hi` is `splitN`. -/
theorem partition_split_hi (l : List Std.U64) (sl : Sorted l) (lo hi : Nat) (le : lo ≤ hi)
    (hl : hi ≤ l.length) (s : List Std.U64) (hsv : s = (l.drop lo).take (hi - lo))
    (bound : Std.U64) (i : Nat) (h : i = (s.takeWhile (fun x => decide (x < bound))).length) :
    lo + i = splitN l lo hi bound.val := by
  have := takeWhile_len_splitN l sl lo hi bound.val le hl s hsv
    (fun x => decide (x < bound)) (by
      intro x; apply decide_eq_decide.mpr; constructor <;> intro h <;> scalar_tac)
  have bd := splitN_bounds l lo hi bound.val le
  omega

theorem takeWhile_len_splitN_full (l : List Std.U64) (sl : Sorted l) (bound : Std.U64) :
    (l.takeWhile (fun x => decide (x < bound))).length = splitN l 0 l.length bound.val := by
  have := takeWhile_len_splitN l sl 0 l.length bound.val (Nat.zero_le _) (le_refl _) l (by simp)
    (fun x => decide (x < bound)) (by
      intro x; apply decide_eq_decide.mpr; constructor <;> intro h <;> scalar_tac)
  simpa using this

/-- The inputs of a multi-proof that `multi_list` accepts: strictly ascending locations and
positions, and an element for each location. -/
structure WfInputs {E D : Type _} (inputs : multi.Multi E D) : Prop where
  locs : Sorted inputs.locations.val
  pos : Sorted inputs.positions.val
  len : inputs.locations.length = inputs.elements.length

/-- `slice::binary_search` on strictly ascending positions finds what `findN` finds. -/
theorem bsearch.spec (positions : Slice Std.U64) (hs : Sorted positions.val) (p : Std.U64) :
    core.slice.Slice.binary_search core.cmp.OrdU64 positions p ⦃ r => match r with
      | .Ok i => findN positions.val p.val 0 positions.length = some i.val
      | .Err _ => findN positions.val p.val 0 positions.length = none ⦄ := by
  apply WP.spec_mono (core.slice.Slice.binary_search.spec core.cmp.OrdU64 core.cmp.impls.OrdU64.cmp
    (fun a b => rfl) positions p (fun i j hi hj hij => by
      simp only [core.cmp.impls.OrdU64.cmp, Nat.compare_eq_lt]
      exact hs i j hij hj))
  rintro (i | i) hr
  · obtain ⟨hi, hv⟩ := hr
    exact findN_complete positions.val hs p.val 0 positions.length i.val
      (Nat.zero_le _) hi (le_refl _) (by rw [hv])
  · obtain ⟨-, hn, -⟩ := hr
    by_contra hne
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨-, -, hj', hv⟩ := findN_some _ _ _ _ _ hj
    apply hn
    have : positions.val[j] = p := UScalar.eq_of_val_eq hv
    rw [← this]
    exact List.getElem_mem hj'

section Witness

variable {E D : Type _}

@[step] theorem witness.spec (C : core.marker.Copy D) (inputs : multi.Multi E D) (p : Std.U64)
    (hs : Sorted inputs.positions.val) :
    multi.witness C inputs p ⦃ o => o = witnessN inputs p.val ⦄ := by
  unfold multi.witness
  step with core.slice.Slice.binary_search.spec core.cmp.OrdU64 core.cmp.impls.OrdU64.cmp
    (fun a b => rfl) inputs.positions p (fun i j hi hj hij => by
      simp only [core.cmp.impls.OrdU64.cmp, Nat.compare_eq_lt]
      exact hs i j hij hj) as ⟨r, hr⟩
  rcases r with i | i
  · obtain ⟨hi, hv⟩ := hr
    have hf := findN_complete inputs.positions.val hs p.val 0 inputs.positions.length i.val
      (Nat.zero_le _) hi (le_refl _) (by rw [hv])
    simp only [core.result.Result.ok, Std.bind_ok, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch_some]
    unfold witnessN
    rw [hf]
    split
    · step*
    · simp_all [Slice.len, Slice.length]
  · obtain ⟨-, hn, -⟩ := hr
    have hf : findN inputs.positions.val p.val 0 inputs.positions.length = none := by
      by_contra hne
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨-, -, hj', hv⟩ := findN_some _ _ _ _ _ hj
      apply hn
      have : inputs.positions.val[j] = p := UScalar.eq_of_val_eq hv
      rw [← this]
      exact List.getElem_mem hj'
    simp only [core.result.Result.ok, Std.bind_ok, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch_none]
    unfold witnessN
    rw [hf]
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

end Witness

end commonware_storage.merkle.formal
