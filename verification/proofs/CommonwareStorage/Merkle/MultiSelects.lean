module

public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.Honest

/-! # `selects`

The extracted `selects` in `storage/src/merkle/formal/claims/terms.rs` checks that the chosen
entries are at strictly ascending locations inside the structure and hold its elements there.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model

variable {N D E : Type _}

/-- `selects` checks that, from index `k` on, each entry of `chosen` is at a location inside
`elements`, above the location of the entry before it, and holds the element there. -/
private theorem as_ref_elemF_selects {AE : core.convert.AsRef E (Slice Std.U8)}
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (e : E) :
    AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := by
  rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp

@[step] theorem selects.spec {F PT NT PHT : Type _} {FI : merkle.Family F PT NT PHT}
    {AE : core.convert.AsRef E (Slice Std.U8)}
    (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (chosen : Slice (merkle.location.Location F × E))
    (elements : Slice E) (k : Std.Usize) :
    formal.claims.terms.selects FI AE chosen elements k ⦃ r =>
      (r = true ↔ ∀ j (hj : j < chosen.length), k.val ≤ j →
        (chosen.val[j]).1.1.val < elements.length ∧
        (∀ h : 0 < j, (chosen.val[j - 1]'(by simp only [Slice.length] at hj; omega)).1.1.val <
          (chosen.val[j]).1.1.val) ∧
        elemF (leafBytes_blanket ae) (chosen.val[j]).2 =
          elemOf (leafBytes_blanket ae) elements.val (chosen.val[j]).1.1.val) ⦄ := by
  have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ :=
    as_ref_elemF_selects ae
  unfold formal.claims.terms.selects
  step*
  · simp; intro j hj hkj; scalar_tac
  all_goals
    have hk : k.val < chosen.val.length := by scalar_tac
    have hck : chosen.val[k.val] = (l, t) := l_post.symm
    have hlocv : location = (chosen.val[k.val]).1.1 := by rw [hck, location_post]
    have hi2 : i2.val = elements.length := by rw [i2_post]; exact cast_len_u64 elements
  · -- a location past the elements
    constructor
    · intro h; cases h
    · intro H
      have := (H k.val hk le_rfl).1
      rw [← hlocv] at this
      scalar_tac
  · -- a location not above the one before
    have hk1 : k.val - 1 < chosen.val.length := by omega
    have hprev : i4 = (chosen.val[k.val - 1]'hk1).1.1 := by
      have e : chosen.val[i3.val]'(by omega) = chosen.val[k.val - 1]'hk1 := by simp only [i3_post]
      rw [i4_post, ← e, ← l1_post]
    constructor
    · intro h; cases h
    · intro H
      have := (H k.val hk le_rfl).2.1 (by scalar_tac)
      rw [← hprev, ← hlocv] at this
      scalar_tac
  · -- the location indexes the elements
    rw [i5_post]
    rw [cast_usize_val elements location (by scalar_tac)]
    scalar_tac
  · -- the entry checks out, and so do the rest
    have hk1 : k.val - 1 < chosen.val.length := by omega
    have hprev : i4 = (chosen.val[k.val - 1]'hk1).1.1 := by
      have e : chosen.val[i3.val]'(by omega) = chosen.val[k.val - 1]'hk1 := by simp only [i3_post]
      rw [i4_post, ← e, ← l1_post]
    have hlt : location.val < elements.val.length := by scalar_tac
    have hi5 : i5.val = location.val := by rw [i5_post]; exact cast_usize_val elements location hlt
    have hat : elemF (leafBytes_blanket ae) (chosen.val[k.val]).2 =
        elemOf (leafBytes_blanket ae) elements.val (chosen.val[k.val]).1.1.val := by
      rw [hck]
      simp only
      rw [← location_post]
      have := b_post.mp ‹_›
      rw [s_post, s1_post, t1_post] at this
      rw [this]
      simp [elemOf, hi5, hlt]
    constructor
    · intro hr j hj hkj
      by_cases hjk : j = k.val
      · subst hjk
        refine ⟨?_, fun _ => ?_, hat⟩
        · rw [← hlocv]; scalar_tac
        · rw [← hprev, ← hlocv]; scalar_tac
      · exact (r_post.mp hr) j hj (by scalar_tac)
    · intro H
      exact r_post.mpr fun j hj hkj => H j hj (by scalar_tac)
  · -- the entry differs from the element
    have hlt : location.val < elements.val.length := by scalar_tac
    have hi5 : i5.val = location.val := by rw [i5_post]; exact cast_usize_val elements location hlt
    constructor
    · intro h; cases h
    · intro H
      have heq := (H k.val hk le_rfl).2.2
      refine absurd (b_post.mpr ?_) ‹¬b = true›
      rw [s_post, s1_post, t1_post]
      rw [hck] at heq
      simp only at heq
      rw [← location_post] at heq
      rw [heq]
      simp [elemOf, hi5, hlt]
  · -- the location indexes the elements
    rw [i5_post]
    rw [cast_usize_val elements location (by scalar_tac)]
    scalar_tac
  · -- the first entry checks out, and so do the rest
    have hlt : location.val < elements.val.length := by scalar_tac
    have hi5 : i5.val = location.val := by rw [i5_post]; exact cast_usize_val elements location hlt
    have hat : elemF (leafBytes_blanket ae) (chosen.val[k.val]).2 =
        elemOf (leafBytes_blanket ae) elements.val (chosen.val[k.val]).1.1.val := by
      rw [hck]
      simp only
      rw [← location_post]
      have := b_post.mp ‹_›
      rw [s_post, s1_post, t1_post] at this
      rw [this]
      simp [elemOf, hi5, hlt]
    constructor
    · intro hr j hj hkj
      by_cases hjk : j = k.val
      · subst hjk
        refine ⟨?_, fun h => ?_, hat⟩
        · rw [← hlocv]; scalar_tac
        · exfalso; scalar_tac
      · exact (r_post.mp hr) j hj (by scalar_tac)
    · intro H
      exact r_post.mpr fun j hj hkj => H j hj (by scalar_tac)
  · -- the first entry differs from the element
    have hlt : location.val < elements.val.length := by scalar_tac
    have hi5 : i5.val = location.val := by rw [i5_post]; exact cast_usize_val elements location hlt
    constructor
    · intro h; cases h
    · intro H
      have heq := (H k.val hk le_rfl).2.2
      refine absurd (b_post.mpr ?_) ‹¬b = true›
      rw [s_post, s1_post, t1_post]
      rw [hck] at heq
      simp only at heq
      rw [← location_post] at heq
      rw [heq]
      simp [elemOf, hi5, hlt]
termination_by chosen.length - k.val
decreasing_by all_goals scalar_decr_tac

end commonware_storage.merkle.formal
