module

public import CommonwareMerkle.Peak

/-! # Clones as a pure function

`clone` of an implementation of `Clone` whose `clone` returns, as a pure function. The specs of
the copies that `Proof::verify_multi_inclusion` and the harness of `verify_multi_binding` make
state their results with it. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal

variable {E : Type _} {CE : core.clone.Clone E}

/-- `clone` as a pure function. -/
noncomputable def cloneF (ce : ∀ e, ∃ v, CE.clone e = ok v) (e : E) : E :=
  Classical.choose (ce e)

/-- `clone` returns `cloneF`. -/
@[step] theorem clone.spec (ce : ∀ e, ∃ v, CE.clone e = ok v) (e : E) :
    CE.clone e ⦃ v => v = cloneF ce e ⦄ := by
  rw [Classical.choose_spec (ce e)]; simp [cloneF]

end commonware_storage.merkle.formal
